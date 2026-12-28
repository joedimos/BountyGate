"""Rules about the bounty file itself. These need no Lean installation."""

import contextlib
import copy
import hashlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from bountygate import bounty, cli, lean, signing  # noqa: E402

SOURCE = "theorem t (f : Nat → Nat) : f 0 = f 1 := by sorry\n"
FINGERPRINT = "sha256:" + "ab" * 32


def example(**changes):
    b = {
        "schema": bounty.SCHEMA, "id": "bg-" + "ab" * 6, "title": "", "created": "2026-01-01", "reward": None,
        "theorem": "t", "fingerprint": FINGERPRINT, "source": SOURCE,
        "source_sha256": hashlib.sha256(SOURCE.encode()).hexdigest(),
        "environment": {"lean": "4.37.1", "packages": []}, "permitted_axioms": list(lean.STANDARD_AXIOMS),
        "vet": {"tool": "test", "hypotheses": {"status": "none", "detail": ""}, "findings": []},
        "accepted": {}, "reviews_required": 2, "reviews": [],
    }
    b.update(changes)
    return b


def review(b, by, verdict="approve"):
    b["reviews"].append({"by": by, "date": "2026-01-01", "fingerprint": b["fingerprint"], "terms": bounty.terms(b),
                         "verdict": verdict, "reads_as": "f takes the same value at 0 and 1"})
    return b


def run(*args):
    out = io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
        status = cli.main([str(a) for a in args])
    return status, out.getvalue()


class Reviews(unittest.TestCase):
    def setUp(self):
        self.approved = review(review(example(), "Ada"), "Emil")

    def test_ready(self):
        self.assertEqual(bounty.problems(self.approved), [])

    def test_any_change_of_terms_voids_approvals(self):
        finding = {"code": "no-witness", "severity": "warning", "message": "m", "detail": ""}
        for change in (
            {"permitted_axioms": ["propext", "Lean.ofReduceBool"]},
            {"environment": {"lean": "4.36.0", "packages": []}},
            {"accepted": {"no-witness": "new reason"}},
            {"vet": {**self.approved["vet"], "findings": [finding]}, "accepted": {"no-witness": "ok"}},
            {"theorem": "u"},
        ):
            with self.subTest(change):
                self.assertIn("needs 2 more", bounty.problems({**self.approved, **change})[-1])

    def test_labels_can_change(self):
        relabelled = {**self.approved, "title": "New title", "reward": {"amount": 100, "currency": "EUR"}}
        self.assertEqual(bounty.problems(relabelled), [])

    def test_rejection_outlives_other_changes(self):
        b = review(self.approved, "Kurt", "reject")
        b["permitted_axioms"] = ["propext"]
        self.assertIn("rejected by Kurt", bounty.problems(review(review(b, "Ada"), "Emil")))
        self.assertEqual(bounty.problems(review(b, "Kurt")), [])

    def test_reviews_without_terms_do_not_count(self):
        for r in self.approved["reviews"]:
            del r["terms"]
        self.assertEqual(len(bounty.problems(self.approved)), 1)

    def test_one_name_typed_two_ways_is_one_person(self):
        for a, b in (("Ada", " ada "), ("Zo\u00eb", "Zoe\u0308"), ("Ada", "Ada\u200b"), ("Ada", "\uff21da")):
            with self.subTest(b):
                self.assertIn("needs 1 more", bounty.problems(review(review(example(), a), b))[0])

    def test_findings_need_answers(self):
        def found(code, severity, accepted=()):
            f = {"code": code, "severity": severity, "message": "m", "detail": ""}
            b = example(reviews_required=0, accepted=dict.fromkeys(accepted, "why"))
            b["vet"]["findings"] = [f, f]
            return bounty.problems(b)
        for code in ("vacuous", "false", "axiom-in-statement", "bad-witness"):
            self.assertEqual(found(code, "blocker"), [f"{code}: m"] * 2)
            self.assertEqual(found(code, "blocker", [code]), [f"{code}: m"] * 2)  # nobody can wave these through
        for code in ("trivial", "known"):
            self.assertEqual(found(code, "blocker"), [f"{code}: m"] * 2)
            self.assertEqual(found(code, "blocker", [code]), [])
        self.assertEqual(found("no-witness", "warning"), ["no-witness has no answer"])
        self.assertEqual(found("no-witness", "warning", ["no-witness"]), [])
        self.assertEqual(found("undocumented-definition", "info"), [])

    def test_counts_what_it_leaves_out(self):
        old = {**example(), "reviews": [{**r, "terms": "sha256:" + "0" * 64} for r in self.approved["reviews"]]}
        self.assertEqual(bounty.problems(old), ["needs 2 more approving reviews (not counting 2 reviews of different terms)"])

    def test_one_person_is_one_review(self):
        b = review(review(example(), "Ada  Lovelace"), " ada lovelace")
        self.assertIn("needs 1 more", bounty.problems(b)[0])


@unittest.skipUnless(shutil.which("ssh-keygen"), "needs ssh-keygen")
class Signatures(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name)
        lines = []
        for who in ("ada", "emil", "mallory"):
            subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-C", "", "-f", str(self.dir / who)], check=True)
            if who != "mallory":
                lines.append(f"{who}@example.com {(self.dir / f'{who}.pub').read_text()}")
        self.signers = self.dir / "signers"
        self.signers.write_text("".join(lines))
        self.path = self.dir / "b.json"
        bounty.save(self.path, example())

    def review(self, by, key=None, *extra):
        args = ["review", self.path, "--by", by, "--approve", "--reads-as", "f is the same at 0 and 1", *extra]
        return run(*args, *(["--sign", self.dir / key] if key else []))

    def status(self):
        return run("status", self.path, "--signers", self.signers)

    def test_signed_approvals_count(self):
        self.assertEqual(self.review("ada@example.com", "ada")[0], 1)
        self.assertEqual(self.review("emil@example.com", "emil", "--signers", self.signers)[0], 0)
        self.assertEqual(self.status()[0], 0)

    def test_unsigned_and_borrowed_approvals_do_not(self):
        self.review("ada@example.com", "ada")
        self.review("emil@example.com")
        self.review("emil@example.com", "mallory")  # not Emil's key
        self.review("mallory@example.com", "mallory")  # not a reviewer
        status, text = self.status()
        self.assertEqual(status, 1)
        self.assertIn("needs 1 more approving review (not counting 3 reviews without a valid signature)", text)
        self.assertEqual(run("status", self.path)[0], 0)  # without --signers, names are taken at face value

    def test_no_required_reviews_still_needs_a_signature(self):
        """Or an edit that sets `reviews_required` to 0 would get past `--signers`."""
        bounty.save(self.path, example(reviews_required=0))
        self.assertEqual(run("status", self.path)[0], 0)
        self.assertIn("needs 1 more approving review", self.status()[1])
        self.review("ada@example.com", "ada")
        self.assertEqual(self.status()[0], 0)

    def test_a_signature_covers_the_review_and_the_terms(self):
        self.review("ada@example.com", "ada")
        self.review("emil@example.com", "emil")
        good = bounty.load(self.path)
        for i, change in enumerate(({"reads_as": "something else"}, {"date": "2020-01-01"}, {"by": "ada@example.com"})):
            with self.subTest(change):
                b = copy.deepcopy(good)
                b["reviews"][1].update(change)
                self.assertEqual(len(bounty.problems(b, self.signers)), 1)
        # Moving old approvals to new terms means changing what was signed.
        b = {**copy.deepcopy(good), "permitted_axioms": ["propext"]}
        for r in b["reviews"]:
            r["terms"] = bounty.terms(b)
        self.assertEqual(bounty.problems(b), [])
        self.assertIn("without a valid signature", bounty.problems(b, self.signers)[0])

    def test_unsigned_approval_does_not_clear_a_rejection(self):
        self.review("ada@example.com", "ada")
        self.review("emil@example.com", "emil")
        run("review", self.path, "--by", "ada@example.com", "--reject", "--reads-as", "this is not what we meant")
        self.review("ada@example.com")
        self.assertIn("rejected by ada@example.com", self.status()[1])

    def test_missing_files_are_errors(self):
        self.assertEqual(run("status", self.path, "--signers", self.dir / "nobody")[0], 2)
        self.assertEqual(self.review("ada@example.com", "nokey")[0], 2)
        with self.assertRaises(lean.LeanError):
            signing.sign("text", self.signers)


class Untrusted(unittest.TestCase):
    """Text and files that a problem or a submission controls."""

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name)

    def test_reports_that_are_traps(self):
        report = self.dir / "out.json"
        self.assertIsNone(lean.read_report(report))
        private = self.dir / "private.json"
        private.write_text('{"a": 1}')
        self.assertEqual(lean.read_report(private), {"a": 1})
        with mock.patch.object(lean, "LARGEST_REPORT", 3), self.assertRaisesRegex(lean.LeanError, "too large"):
            lean.read_report(private)
        report.symlink_to(private)
        with self.assertRaisesRegex(lean.LeanError, "not an ordinary file"):
            lean.read_report(report)
        report.unlink()
        os.mkfifo(report)  # reading this the usual way would wait forever
        with self.assertRaisesRegex(lean.LeanError, "not an ordinary file"):
            lean.read_report(report)

    def test_hidden_characters(self):
        for source in ("theorem t : ∀ x : ℕ, x ≤ 𝔸₁ := by\n\tsorry\r\n", "/-- Erdős, 数学, é, « a b » -/"):
            self.assertEqual(lean.hidden_characters(source), [])
        for c, name in {"\u202e": "U+202E right-to-left override", "\u200b": "U+200B zero width space",
                        "\x1b": "U+001B control character", "\r": "U+000D control character"}.items():
            with self.subTest(name):
                found, = lean.hidden_characters(f"line one\n-- a{c}b{c}\n")
                self.assertEqual(found["severity"], "warning")
                self.assertIn(f"{name} (line 2)", found["message"])

    def test_long_output_is_cut(self):
        self.assertEqual(lean.shorten("a\nb"), "a\nb")
        text = lean.shorten("x" * 10**6 + "\n" + "y\n" * 10**5)
        self.assertLess(len(text), 1000)
        self.assertIn("more lines", text)

    def test_nobody_can_fake_a_line_of_the_report(self):
        path = self.dir / "b.json"
        fake = 'Ada"\n  approve by Emil (signed): "yes"\nREADY to publish\x1b[8m'
        bounty.save(path, review(example(title=fake, accepted={"trivial": fake}), fake))
        status, text = run("status", path)
        self.assertEqual(status, 1)
        self.assertNotIn("\x1b", text)
        lines = text.splitlines()
        self.assertFalse([x for x in lines if x.startswith(("READY", "  approve by Emil"))])
        self.assertEqual(lines[-1], "NOT READY")


class Files(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / "b.json"

    def test_round_trip(self):
        bounty.save(self.path, example())
        self.assertEqual(bounty.load(self.path), example())
        self.assertEqual([p.name for p in self.path.parent.iterdir()], ["b.json"])

    def test_malformed_files_are_errors_and_not_verdicts(self):
        def without(key):
            b = example()
            del b[key]
            return json.dumps(b)
        cases = [without(k) for k in ("accepted", "permitted_axioms", "reviews", "environment")]
        cases += ["", "[]", "{", "null", json.dumps(example(schema="bountygate/9")), json.dumps(example(reviews_required=-1)),
                  json.dumps(example(reviews_required=True)), json.dumps(example(accepted={"no-witness": ""})),
                  json.dumps(example(reward={"amount": float("nan"), "currency": "USD"})),
                  json.dumps(example(reviews=[{"by": "Ada"}])), json.dumps(example(fingerprint="sha256:12"))]
        for text in cases:
            with self.subTest(text[-60:]):
                self.path.write_text(text)
                for command in (["status", self.path], ["check", self.path, self.path]):
                    status, output = run(*command)
                    self.assertEqual(status, 2)
                    self.assertNotIn("Traceback", output)

    def test_files_that_break_parsers(self):
        good = json.dumps(example())
        for name, text in {
            "deep": "[" * 100_000, "long number": '{"schema": ' + "9" * 10_000 + "}", "infinity": good.replace('"reward": null', '"reward": 1e999'),
            "broken Unicode": good.replace('"title": ""', '"title": "\\ud800"'),
            "same key twice": good.replace('"theorem": "t"', '"theorem": "u", "theorem": "t"'),
        }.items():
            with self.subTest(name):
                self.assertNotEqual(text, good)
                self.path.write_text(text)
                status, output = run("status", self.path)
                self.assertEqual(status, 2)
                self.assertIn("not a valid bounty file", output)

    def test_reviews_at_the_same_moment(self):
        bounty.save(self.path, example())
        people = [f"Reviewer {i}" for i in range(12)]
        env = {**os.environ, "PYTHONPATH": str(Path(cli.__file__).parents[1])}
        running = [subprocess.Popen(
            [sys.executable, "-m", "bountygate", "review", self.path, "--by", who, "--reject", "--reads-as", "this is not what we meant"],
            env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) for who in people]
        for p in running:
            p.wait()
        self.assertEqual({r["by"] for r in bounty.load(self.path)["reviews"]}, set(people))

    def test_reviewing_a_bounty_that_changes(self):
        bounty.save(self.path, example())
        def edit_and_sign(text, key):
            bounty.save(self.path, example(theorem="u"))
            return "signature"
        with mock.patch.object(cli.signing, "sign", side_effect=edit_and_sign):
            status, text = run("review", self.path, "--by", "Ada", "--approve", "--reads-as", "f is the same at both", "--sign", "k")
        self.assertEqual(status, 2)
        self.assertIn("changed while you were reviewing", text)
        self.assertEqual(bounty.load(self.path)["reviews"], [])

    def test_reviews_say_something(self):
        bounty.save(self.path, example())
        for who, text in ((" \u200b", "f is the same at both"), ("Ada", "looks fine to me")):
            self.assertEqual(run("review", self.path, "--by", who, "--approve", "--reads-as", text)[0], 2)
        self.assertEqual(bounty.load(self.path)["reviews"], [])

    def test_published_terms(self):
        b = review(review(example(), "Ada"), "Emil")
        bounty.save(self.path, b)
        status, text = run("check", self.path, self.path, "--terms", "sha256:" + "0" * 64)
        self.assertEqual(status, 2)
        self.assertIn("not the terms that were published", text)
        with mock.patch.object(lean, "vet", side_effect=lean.LeanError("got as far as vetting")):
            self.assertIn("got as far", run("check", self.path, self.path, "--terms", bounty.terms(b))[1])

    def test_status_as_json(self):
        bounty.save(self.path, review(example(accepted={"trivial": "a warm-up"}), "Ada"))
        self.assertIn('accepted trivial: "a warm-up"', run("status", self.path)[1])
        status, text = run("status", self.path, "--json")
        self.assertEqual(status, 1)
        self.assertEqual(json.loads(text)["problems"], ["needs 1 more approving review"])

    def test_not_utf8(self):
        self.path.write_bytes(b"\xff\xfe")
        self.assertEqual(run("vet", self.path)[0], 2)

    def test_a_crash_is_not_a_rejection(self):
        bounty.save(self.path, example())
        with mock.patch.object(cli, "problems", side_effect=KeyError("boom")):
            self.assertEqual(run("status", self.path)[0], 2)

    def test_bad_numbers(self):
        for flags in (["--reviews", -1], ["--reward", "nan"], ["--reward", -5], ["--budget", 0], ["--timeout", 0]):
            with self.subTest(flags), self.assertRaises(SystemExit) as e:
                run("lock", self.path, *flags)
            self.assertEqual(e.exception.code, 2)


def report(*findings, **changes):
    return {"theorem": "t", "statement": "∀ f, f 0 = f 1", "statement_raw": "raw", "definitions": [{"name": "Good", "kind": "def", "type": "Prop", "doc": ""}],
            "fingerprint": FINGERPRINT, "environment": {"lean": "4.37.1", "packages": []}, "sandboxed": True,
            "hypotheses": {"status": "satisfiable", "detail": "at f := id"},
            "findings": [{"code": c, "severity": s, "message": f"about {c}", "detail": ""} for c, s in findings], **changes}


class Commands(unittest.TestCase):
    """What the commands say and which code they exit with, with Lean itself replaced."""

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name)
        self.file, self.path = self.dir / "t.lean", self.dir / "b.json"
        self.file.write_text(SOURCE)

    def vetting(self, *findings, **changes):
        return mock.patch.object(lean, "vet", return_value=report(*findings, **changes))

    def judging(self, accepted, **changes):
        reasons = [] if accepted else [{"step": "s", "message": "it is wrong", "detail": "\n".join(map(str, range(20)))}]
        return mock.patch.object(lean, "compare", return_value={
            "accepted": accepted, "sandboxed": True, "kernels": ["Lean default"], "reasons": reasons, **changes})

    def test_the_problem_in_words(self):
        source = self.dir / "p.lean"
        source.write_text("theorem t : 1 = 2 := by sorry")
        words = self.dir / "words.txt"
        words.write_text("One equals two.\n")
        shown = {}
        for i, text in enumerate(("One equals two.", f"@{words}")):
            out = self.dir / f"w{i}.json"
            with mock.patch.object(lean, "vet", return_value=report()):
                self.assertEqual(run("lock", source, "-o", out, "--informal", text)[0], 0)
            b = bounty.load(out)
            self.assertEqual(b["informal"], "One equals two.")
            shown[i] = bounty.terms(b)
            self.assertIn("in words: One equals two.", run("status", out)[1])
            self.assertNotEqual(bounty.terms({**b, "informal": "One equals three."}), shown[i])
        self.assertEqual(shown[0], shown[1])
        with mock.patch.object(lean, "vet", return_value=report()):
            self.assertEqual(run("lock", source, "-o", self.dir / "x.json", "--informal", " ")[0], 2)

    def test_vet(self):
        for findings, status, verdict in (
            ((), 0, "CLEAN"), ((("no-witness", "warning"), ("no-witness", "warning")), 0, "NEEDS ANSWERS: 1 warning"),
            ((("undocumented-definition", "info"), ("false", "blocker")), 1, "BLOCKED: 1 problem"),
        ):
            with self.subTest(verdict), self.vetting(*findings):
                got, text = run("vet", self.file)
                self.assertEqual(got, status)
                self.assertIn(verdict, text)
                self.assertIn("the hypotheses can hold: at f := id", text)
                self.assertNotIn("raw form", text)
        self.assertLess(text.index("false:"), text.index("undocumented-definition:"))  # the worst comes first
        with self.vetting(("custom-notation", "warning"), sandboxed=False):
            text = run("vet", self.file)[1]
            self.assertIn("raw form: raw", text)
            self.assertIn("ran without a sandbox", text)
            self.assertEqual(json.loads(run("vet", self.file, "--json")[1].partition("\n")[2])["theorem"], "t")

    def test_lock(self):
        args = ["lock", self.file, "-o", self.path, "--reward", "50", "--title", "A title"]
        with self.vetting(("no-witness", "warning")):
            status, text = run(*args)
            self.assertEqual((status, self.path.exists()), (1, False))
            self.assertIn("no-witness has no answer", text)
            for accept in ("no-witness", "no-witness= ", "typo=because"):
                self.assertEqual(run(*args, "--accept", accept)[0], 2)
            self.assertEqual(run(*args, "--accept", "no-witness=it is fine", "--axiom", "propext", "--axiom", "Extra")[0], 0)
            b = bounty.load(self.path)
            self.assertEqual((b["reward"], b["title"], b["reviews_required"]), ({"amount": 50, "currency": "USD"}, "A title", 2))
            self.assertEqual((b["accepted"], b["permitted_axioms"]), ({"no-witness": "it is fine"}, ["propext", "Extra"]))
            self.assertRegex(b["id"], "^bg-[0-9a-f]{12}$")
            self.assertIn("non-standard axioms: Extra", run("status", self.path)[1])
        with self.vetting():
            self.assertEqual(run(*args)[0], 2)  # there is a bounty already
            self.assertEqual(run(*args, "--force")[0], 0)
            self.assertEqual(bounty.load(self.path)["permitted_axioms"], lean.STANDARD_AXIOMS)

    def test_byte_order_mark(self):
        self.file.write_bytes(b"\xef\xbb\xbf" + SOURCE.encode())
        with self.vetting() as vet:
            run("vet", self.file)
        self.assertEqual(vet.call_args.args[0], SOURCE)

    def test_two_locks_at_the_same_moment(self):
        def vet_slowly(*args, **options):
            self.path.write_text("somebody else's bounty")
            return report()
        with mock.patch.object(lean, "vet", side_effect=vet_slowly):
            self.assertEqual(run("lock", self.file, "-o", self.path)[0], 2)
        self.assertEqual(self.path.read_text(), "somebody else's bounty")

    def test_check(self):
        ready = review(review(example(), "Ada"), "Emil")
        bounty.save(self.path, ready)
        check = ["check", self.path, self.file]
        with self.vetting(), self.judging(True) as judge:
            status, text = run(*check)
            self.assertEqual(status, 0)
            self.assertTrue(text.startswith("ACCEPTED"))
            self.assertEqual(json.loads(run(*check, "--json")[1])["terms"], bounty.terms(ready))
            self.assertEqual(judge.call_count, 2)
        with self.vetting(), self.judging(False, sandboxed=False):
            status, text = run(*check)
            self.assertEqual(status, 1)
            self.assertTrue(text.startswith("REJECTED"))
            self.assertIn("it is wrong", text)
            self.assertIn("ran without a sandbox", text)

    def test_check_does_not_judge_a_bad_bounty(self):
        ready = review(review(example(), "Ada"), "Emil")
        package = {"name": "p", "type": "git", "url": "u", "rev": "r"}
        for name, b, now, words in (
            ("not reviewed", example(), report(), "not ready"),
            ("edited", ready, report(fingerprint="sha256:" + "0" * 64), "no longer matches its fingerprint"),
            ("false", ready, report(("false", "blocker")), "does not pass vetting"),
            ("runs code", ready, report(("runs-code", "warning")), "does not pass vetting"),
            ("forged", review(review(example(statement="1 = 1"), "Ada"), "Emil"), report(), "not what Lean reports"),
            ("dependencies", review(review(example(environment={"lean": "4.37.1", "packages": [package]}), "Ada"), "Emil"),
             report(), "pass --project"),
        ):
            with self.subTest(name), mock.patch.object(lean, "vet", return_value=now), self.judging(True) as judge:
                bounty.save(self.path, b)
                status, text = run("check", self.path, self.file)
                self.assertEqual(status, 2)
                self.assertIn(words, text)
                self.assertFalse(judge.called)
        # Findings that do not make a payout wrong do not stop it either.
        with self.vetting(("no-witness", "warning"), ("trivial", "blocker")), self.judging(True):
            bounty.save(self.path, ready)
            self.assertEqual(run("check", self.path, self.file)[0], 0)
        with self.vetting(("false", "blocker")), self.judging(True):
            bounty.save(self.path, example())
            self.assertEqual(run("check", self.path, self.file, "--even-if-not-ready")[0], 0)


class Judge(unittest.TestCase):
    def verdict(self, stdout, code=0, stderr=""):
        done = mock.Mock(stdout=stdout, returncode=code, stderr=stderr)
        with mock.patch.object(lean, "_run", return_value=done):
            return lean.compare(example(), "")

    def test_needs_both_the_report_and_the_exit_code(self):
        ok = json.dumps({"judgement": "accepted", "sandboxed": True, "report": {}})
        self.assertTrue(self.verdict(ok)["accepted"])
        self.assertFalse(self.verdict(ok, code=1)["accepted"])
        self.assertFalse(self.verdict(ok.replace("accepted", "failure"))["accepted"])

    def test_reads_the_reports_of_old_and_new_judges(self):
        failure = {"output": {"str": {"string": "Const does not match"}}, "judgement": "failure"}
        for compared in (failure, {"comparator": failure}):  # up to Lean 4.37, and from 4.38
            skipped = {"Lean default": {"output": {"str": {"string": ""}}, "judgement": "skipped"}}
            r = self.verdict(json.dumps({"judgement": "failure", "sandboxed": True, "report": {
                "compare_statements": compared, "kernel_reports": skipped}}), code=1)
            self.assertEqual([(x["step"], x["detail"]) for x in r["reasons"]], [("compare_statements", "Const does not match")])
            self.assertEqual(r["kernels"], [])

    def test_no_report_is_an_error(self):
        ok = json.dumps({"judgement": "accepted"})
        for text in ("", "[]", "oops", ok + ok, "stray " + ok):
            with self.subTest(text), self.assertRaises(lean.LeanError):
                self.verdict(text)

    def test_versions_without_a_usable_judge(self):
        for version, usable in {"4.35.0": False, "4.36.0": False, "4.37.0-rc1": True, "4.40.1": True, "5.0.0": True}.items():
            self.assertEqual(lean.can_judge(version), usable, version)
        with self.assertRaisesRegex(lean.LeanError, "4.37 or later"):
            lean.compare(example(environment={"lean": "4.36.0", "packages": []}), "")

    def test_dependencies_must_be_rebuildable(self):
        packages = [{"name": "mine", "type": "path"}]
        with self.assertRaisesRegex(lean.LeanError, "local path"):
            lean.compare(example(environment={"lean": "4.37.1", "packages": packages}), "")

    def test_control_characters_are_not_printed(self):
        self.assertNotIn("\x1b", cli.printable("\x1b[2JACCEPTED"))


class Schema(unittest.TestCase):
    def test_agrees_with_jsonschema(self):
        try:
            import jsonschema
        except ImportError:
            self.skipTest("jsonschema is not installed")
        schema = json.loads(bounty.SCHEMA_FILE.read_text(encoding="utf-8"))
        for b in (example(), review(example(), "Ada"), example(id="x"), example(reviews_required="2"), example(reward={})):
            ours = theirs = True
            try:
                bounty.validate(copy.deepcopy(b), schema, "the file")
            except lean.LeanError:
                ours = False
            try:
                jsonschema.validate(b, schema)
            except jsonschema.ValidationError:
                theirs = False
            self.assertEqual(ours, theirs)


if __name__ == "__main__":
    unittest.main()
