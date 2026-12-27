"""Rules about the bounty file itself. These need no Lean installation."""

import contextlib
import copy
import hashlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from bountygate import bounty, cli, lean  # noqa: E402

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

    def test_one_person_is_one_review(self):
        b = review(review(example(), "Ada  Lovelace"), " ada lovelace")
        self.assertIn("needs 1 more", bounty.problems(b)[0])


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
