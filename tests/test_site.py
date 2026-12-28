"""Checking a folder of bounties, and the pages made from it. Lean itself is replaced."""

import html.parser
import json
import shutil
import sys
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE)]

from bountygate import bounty, lean, site
from test_bounty import example, report, review
from test_submissions import PROOF, Case

HOSTILE = '<script>alert(1)</script>"\'><img src=x onerror=alert(1)>\u202eevil\x1b[2J &amp;'


class Tags(html.parser.HTMLParser):
    def __init__(self, text):
        super().__init__()
        self.tags, self.attributes, self.open, self.text = [], [], [], ""
        self.feed(text)
        self.close()

    def handle_starttag(self, tag, attrs):
        self.tags.append(tag)
        self.attributes += attrs
        if tag not in ("meta", "link", "br"):
            self.open.append(tag)

    def handle_endtag(self, tag):
        assert self.open.pop() == tag, tag

    def handle_data(self, data):
        self.text += data


class Site(Case):
    def setUp(self):
        super().setUp()
        self.folder, self.out = self.dir / "bounties", self.dir / "out"
        self.folder.mkdir()
        self.path, self.log = self.folder / "b.json", self.folder / "b.log.jsonl"
        (self.dir / "b.json").rename(self.path)

    def add(self, name, mark="cd", reviewed=True, **changes):
        b = example(fingerprint="sha256:" + mark * 32, id="bg-" + mark * 6, **changes)
        if reviewed:
            review(review(b, "Ada"), "Emil")
        bounty.save(self.folder / name, b)
        return b

    def build(self, *args, status=0):
        return self.ok("site", self.folder, "-o", self.out, *args, status=status)

    def page(self, name="index.html"):
        return (self.out / name).read_text(encoding="utf-8")

    def states(self):
        self.build()
        return {b["title"]: b["state"] for b in json.loads(self.page("bounties.json"))["bounties"]}

    def test_states(self):
        self.publish(title="A", deadline="2030-01-05T00:00:00Z")
        self.add("sub.json", title="B", reviewed=False)
        self.assertEqual(self.states(), {"A": "open", "B": "review"})
        self.seal("Ada", PROOF + " ")
        self.seal("Emil")
        self.later(days=5)
        self.assertEqual(self.states()["A"], "judging")
        self.reveal("Emil")
        self.assertEqual(self.states()["A"], "judging")
        self.reveal("Ada", accepted=False)
        self.assertEqual(self.states()["A"], "won")
        self.assertIn("by Emil", Tags(self.page()).text)
        self.log.unlink()
        self.assertEqual(self.states()["A"], "closed")

    def test_pages_are_well_formed_and_safe(self):
        self.seal("Ada")
        payment = "https://pay.example/x?a=1&b=2"
        self.add("h.json", title=HOSTILE, theorem=HOSTILE, statement_raw=HOSTILE, informal=HOSTILE, payment=payment,
                 examples=[{"name": "x", "statement": HOSTILE, "status": "unknown"}], accepted={HOSTILE: HOSTILE},
                 reward={"amount": 1234.5, "currency": HOSTILE}, deadline="2030-02-01T00:00:00Z",
                 environment={"lean": HOSTILE, "packages": [{"name": HOSTILE, "rev": HOSTILE}]})
        b = bounty.load(self.folder / "h.json")
        b["reviews"][0]["reads_as"] = b["reviews"][0]["by"] = b["reviews"][0]["date"] = HOSTILE
        bounty.save(self.folder / "h.json", b)
        self.build("--title", HOSTILE)
        pages = list(self.out.glob("*.html"))
        self.assertEqual(len(pages), 3)
        for page in pages:
            text = page.read_text(encoding="utf-8")
            tags = Tags(text)
            self.assertEqual(tags.open, [])
            self.assertFalse({"script", "img", "iframe", "form", "style"} & set(tags.tags))
            self.assertFalse([k for k, _ in tags.attributes if k.startswith("on") or k == "style"])
            self.assertNotIn("\u202e", text)
            self.assertNotIn("\x1b", text)
            for key, value in tags.attributes:
                if key == "href":
                    self.assertRegex(value, r"^(style\.css|index\.html|bg-[0-9a-f]{12}-[0-9a-f]{8}\.html|files/bg-[0-9a-f-]+\.json"
                                            r"|https://github\.com/joedimos/BountyGate|https://pay\.example/x\?a=1&b=2)$")
                    if not value.startswith("https"):
                        self.assertTrue((self.out / value).exists(), value)
        self.assertIn(HOSTILE.split("\u202e")[0], Tags(self.page(site.Item(self.folder, self.folder / "h.json", None, self.time).page)).text)

    def test_what_the_pages_say(self):
        def page(name):
            return Tags(self.page(site.Item(self.folder, self.folder / name, None, self.time).page)).text

        self.add("open.json", title="Open one", deadline="2030-02-01T12:30:00Z", payment="https://pay.example/1",
                 examples=[{"name": "x", "statement": "Good 1", "status": "holds"}, {"name": "y", "statement": "Good 2", "status": "unknown"}])
        self.add("review.json", "ef", title="New one", reviewed=False, reward={"amount": 5, "currency": "EUR"})
        b = bounty.load(self.folder / "review.json")
        review(b, "Ada")
        b["reviews"][0].update(verdict="reject", terms="sha256:" + "0" * 64)
        bounty.save(self.folder / "review.json", b)
        self.path.unlink()
        self.build()
        front, text, other = Tags(self.page()).text, page("open.json"), page("review.json")
        self.assertIn("1 bounty open", front)
        self.assertIn("until 2030-02-01", front)
        self.assertLess(front.index("Open one"), front.index("New one"))
        self.assertIn("until 2030-02-01 12:30 UTC", text)
        self.assertIn("Take part", text)
        self.assertNotIn("Not open yet", text)
        self.assertIn("handled at pay.example, not here", text)
        self.assertNotIn("Good 1 (", text)
        self.assertIn("Good 2 (unknown)", text)
        self.assertIn(": approved", text)
        self.assertNotIn("other terms", text)
        self.assertNotIn("signed)", text)
        self.assertIn("Not open yet", other)
        self.assertNotIn("Take part", other)
        self.assertNotIn("Payment", other)
        self.assertIn("REJECTED, for other terms", other)
        (self.dir / "signers").write_text("")
        self.build("--signers", self.dir / "signers")
        self.assertIn("(not signed)", page("open.json"))
        self.assertIn("0 bounties open", Tags(self.page()).text)  # because nobody signed

    def test_the_downloaded_bounty_has_the_same_terms(self):
        self.build()
        entry = json.loads(self.page("bounties.json"))["bounties"][0]
        self.assertEqual(bounty.terms(bounty.load(self.out / entry["file"])), entry["terms"])

    def test_payment_links(self):
        for bad in ("http://x.org", "https://", "javascript:alert(1)", "https://user@x.org/", "https://x.org/ y", "https://x\u202e.org", "https://["):
            self.assertFalse(site.is_web_address(bad), bad)
        source = self.dir / "p.lean"
        source.write_text(PROOF)
        with mock.patch.object(lean, "vet", return_value=report()):
            self.refused("https", "lock", source, "-o", self.dir / "n.json", "--payment", "http://x.org")
            self.ok("lock", source, "-o", self.dir / "n.json", "--payment", "https://x.org/1")
        b = bounty.load(self.dir / "n.json")
        self.assertNotEqual(bounty.terms(b), bounty.terms({**b, "payment": "https://evil.org"}))

    def test_duplicates(self):
        self.add("copy.json", "ab", title="Copy")
        text = self.build(status=1)
        self.assertIn("the same statement in b.json and copy.json", text)
        self.assertFalse(self.out.exists())
        self.publish(title="First", deadline="2030-01-01T00:00:00Z")
        self.later(days=1)
        self.build()  # the first one is over
        shutil.copy(self.path, self.folder / "again.json")
        self.assertIn("the same bounty more than once", self.build(status=1))
        (self.folder / "again.json").unlink()
        page = [b["page"] for b in json.loads(self.page("bounties.json"))["bounties"] if b["title"] == "Copy"][0]
        self.assertIn("exactly the same statement: First (closed)", Tags(self.page(page)).text)

    def test_a_solved_statement_is_not_offered_again(self):
        self.seal("Ada")
        self.reveal("Ada")
        self.build()
        self.add("copy.json", "ab", title="Copy")
        self.assertIn("the same statement in copy.json and b.json (solved already)", self.build(status=1))

    def test_what_is_wrong(self):
        self.seal("Ada")
        for name, text, why in (("x.json", "{", "not a valid bounty file"), ("y.log.jsonl", "", "no bounty for this log")):
            (self.folder / name).write_text(text)
            self.assertIn(why, self.build(status=1))
            (self.folder / name).unlink()
        self.build()
        edited = bounty.load(self.path)
        edited["source"] += " "
        bounty.save(self.folder / "e.json", {**edited, "fingerprint": "sha256:" + "ef" * 32})
        text = self.build(status=1)
        self.assertIn("e.json: the Lean source was changed after locking", text)
        self.assertIn("e.json: the id does not belong", text)
        (self.folder / "e.json").unlink()
        self.publish(reveal_days=2)
        self.assertIn("changed after somebody handed in a seal", self.build(status=1))
        self.refused("no folder", "site", self.dir / "nothing")
        self.ok("site", self.out / "files" / "..", "--title", "x", status=1)  # its bounties.json is not a bounty

    def test_an_earlier_copy(self):
        self.seal("Ada")
        before = self.dir / "before"
        shutil.copytree(self.folder, before)
        self.build("--before", before)
        self.seal("Emil")
        self.reveal("Emil")
        text = self.build("--before", before)
        self.assertIn("+ b.log.jsonl: seal 3 by Emil", text)
        self.assertIn("+ b.log.jsonl: seal 3 was opened, and the proof ACCEPTED", text)
        self.assertNotIn("seal 2", text)
        text = self.log.read_text(encoding="utf-8")
        self.log.unlink()
        self.assertIn("missing or changed", self.build("--before", before, status=1))
        self.path.unlink()
        self.assertIn("missing or changed", self.build("--before", before, status=1))
        shutil.copy(before / "b.json", self.path)
        self.log.write_text(text, encoding="utf-8")
        self.build("--before", before)

    def test_vetting_what_is_new(self):
        before = self.dir / "before"
        shutil.copytree(self.folder, before)
        b = self.add("new.json")
        good = report(fingerprint=b["fingerprint"])
        with mock.patch.object(lean, "vet", return_value=good) as vet:
            self.build("--vet", "--before", before)
            self.assertEqual(vet.call_count, 1)
        bounty.save(self.folder / "new.json", {**b, "vet": {**b["vet"], "budget": 1}})
        with mock.patch.object(lean, "vet", return_value=good) as vet:
            self.build("--vet", "--before", before)
            self.assertEqual(vet.call_args.args[3], lean.BUDGET)
        for answer, why in ((report(("vacuous", "blocker"), fingerprint=b["fingerprint"]), "new.json: vacuous"),
                            (report(("runs-code", "warning"), fingerprint=b["fingerprint"]), "new.json: runs-code"),
                            (report(), "no longer matches its fingerprint")):
            with mock.patch.object(lean, "vet", return_value=answer):
                self.assertIn(why, self.build("--vet", "--before", before, status=1))
        self.add("new.json", environment={"lean": "4.37.1", "packages": [{"name": "mathlib", "rev": "x"}]})
        self.assertIn("pass --project", self.build("--vet", "--before", before, status=1))

    def test_a_file_that_misreports_its_vetting(self):
        before = self.dir / "before"
        before.mkdir()
        self.path.unlink()
        shown = [{"name": "t.example", "statement": "Good 1", "status": "holds"}]
        good = report(examples=shown)
        honest = {k: good[k] for k in ("statement", "statement_raw", "definitions", "examples")}
        for changes, findings, why in (
                ({}, [], None),
                ({"examples": []}, [], "the examples in the file"),
                ({"examples": [{**shown[0], "statement": "Good 2"}]}, [], "the examples in the file"),
                ({"statement": "∀ f, f 0 = 0"}, [], "the statement in the file is not what Lean reports"),
                ({"statement_raw": "other"}, [], "the statement_raw in the file"),
                ({"definitions": []}, [], "the definitions in the file"),
                ({}, [("nat-subtraction", "warning")], "nat-subtraction has no answer"),
                ({"accepted": {"nat-subtraction": "it stays positive"}}, [("nat-subtraction", "warning")], None)):
            self.add("new.json", "ab", **{**honest, **changes})
            with self.subTest(changes=changes, findings=findings), \
                    mock.patch.object(lean, "vet", return_value={**report(*findings), "examples": shown}):
                text = self.build("--vet", "--before", before, status=1 if why else 0)
                if why:
                    self.assertIn("new.json: " + why, text)

    def test_an_empty_folder(self):
        self.path.unlink()
        self.build()
        self.assertIn("no bounties yet", self.page())


if __name__ == "__main__":
    unittest.main()
