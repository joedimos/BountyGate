"""Run with: python3 -m unittest discover tests

Needs `lean` and `lake` on PATH. The judging tests also need bubblewrap and an
ordinary (non-root) user, and are skipped without them.
"""

import contextlib
import io
import json
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from bountygate import cli, lean  # noqa: E402

PROBLEMS, SOLUTIONS = HERE / "problems", HERE / "solutions"
CAN_JUDGE = os.geteuid() != 0 and bool(lean.sandbox(Path(tempfile.gettempdir())))


# Optional: a built project that depends on Mathlib, for the Mathlib tests.
MATHLIB = os.environ.get("BOUNTYGATE_MATHLIB")


def vet(name=None, source=None, theorem=None, project=None):
    return lean.vet(source or (PROBLEMS / f"{name}.lean").read_text(), theorem, project)


def codes(report, severity=None):
    return {f["code"] for f in report["findings"] if severity in (None, f["severity"])}


def run(*args):
    out = io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
        status = cli.main([str(a) for a in args])
    return status, out.getvalue()


class Vet(unittest.TestCase):
    def test_good_statement_is_clean(self):
        r = vet("good")
        self.assertEqual(codes(r, "blocker") | codes(r, "warning"), set())
        self.assertEqual(r["hypotheses"]["status"], "satisfiable")

    def test_blockers(self):
        for name, code in {
            "vacuous": "vacuous", "vacuous_struct": "vacuous", "false": "false", "trivial": "trivial",
            "axiom": "axiom-in-statement", "sorried_def": "unfinished-definition", "exists_implies": "trivial", "known": "known",
        }.items():
            with self.subTest(name):
                self.assertIn(code, codes(vet(name), "blocker"))

    def test_warnings(self):
        for name, code in {
            "placeholder": "placeholder-definition", "instance": "overridden-instance",
            "notation": "custom-notation", "false": "nat-subtraction", "exists_implies": "exists-implies",
        }.items():
            with self.subTest(name):
                self.assertIn(code, codes(vet(name), "warning"))

    def test_open_conjecture_is_not_called_false_or_trivial(self):
        r = vet(source="def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1\n"
                       "theorem collatz (n : Nat) (h : n > 0) : ∃ k, Nat.repeat step k n = 1 := by sorry\n")
        self.assertEqual(codes(r, "blocker"), set())
        self.assertEqual(r["hypotheses"]["status"], "satisfiable")

    def test_witness_must_be_complete_and_on_topic(self):
        base = (PROBLEMS / "good.lean").read_text()
        unfinished = base.replace("⟨0, 0, ⟨0, 0, rfl⟩, ⟨0, 0, rfl⟩, trivial⟩", "sorry")
        self.assertIn("bad-witness", codes(vet(source=unfinished), "blocker"))
        head = base[:base.index("theorem sum_two_squares_mul.witness")]
        off_topic = head + "theorem sum_two_squares_mul.witness : True := trivial\n"
        self.assertIn("bad-witness", codes(vet(source=off_topic), "blocker"))

    def test_already_proved(self):
        r = vet(source="theorem t (f : Nat → Nat) (h : ∀ n, f (n+1) = f n) : ∀ n, f n = f 0 := by\n"
                       "  intro n; induction n with\n  | zero => rfl\n  | succ n ih => rw [h, ih]\n")
        self.assertIn("already-proved", codes(r))

    def test_errors_are_reported(self):
        with self.assertRaises(lean.LeanError):
            vet(source="theorem t : 1 = := by sorry")
        with self.assertRaises(lean.LeanError):
            vet(source="theorem a : True := trivial\ntheorem b : True := trivial")


class Fingerprint(unittest.TestCase):
    base = "/-- d -/\ndef P (n : Nat) : Prop := ∃ k, n = 2 * k\ntheorem t (n : Nat) (h : P n) : P (n * n) := by sorry\n"

    def fp(self, source):
        return vet(source=source)["fingerprint"]

    def test_ignores_presentation(self):
        renamed = self.base.replace("(n : Nat) (h : P n) : P (n * n)", "{x : Nat}\n   -- even\n  (hx : P x) : P (x * x)")
        self.assertEqual(self.fp(self.base), self.fp(renamed))
        self.assertEqual(self.fp(self.base), self.fp(self.base.replace("theorem t ", "theorem even_square ")))

    def test_sees_meaning(self):
        self.assertNotEqual(self.fp(self.base), self.fp(self.base.replace("2 * k", "3 * k")))
        self.assertNotEqual(self.fp(self.base), self.fp(self.base.replace("P (n * n)", "P (n + n)")))


class Workflow(unittest.TestCase):
    def setUp(self):
        self.dir = Path(tempfile.mkdtemp())
        self.bounty = self.dir / "bounty.json"
        self.addCleanup(shutil.rmtree, self.dir)

    def lock(self, name="good", *extra):
        return run("lock", PROBLEMS / f"{name}.lean", "-o", self.bounty, *extra)

    def approve(self, who):
        return run("review", self.bounty, "--by", who, "--approve", "--reads-as", "Products of sums of two squares are sums of two squares")

    def test_bad_statements_cannot_be_locked(self):
        for name in ("vacuous", "false", "trivial", "placeholder"):
            with self.subTest(name):
                self.assertEqual(self.lock(name)[0], 1)
                self.assertFalse(self.bounty.exists())

    def test_vacuous_cannot_be_waved_through_but_easy_can(self):
        self.assertEqual(self.lock("vacuous", "--accept", "vacuous=trust me")[0], 1)
        self.assertEqual(self.lock("trivial", "--accept", "trivial=a warm-up for students")[0], 0)

    def test_warnings_need_a_reason(self):
        self.assertEqual(self.lock("notation", "--accept", "custom-notation=")[0], 2)
        self.assertEqual(self.lock("notation", "--accept", "custom-notation=read in raw form")[0], 0)

    def test_two_different_people_must_approve(self):
        self.assertEqual(self.lock()[0], 0)
        self.assertEqual(self.approve("Ada")[0], 1)
        self.assertEqual(self.approve("ada ")[0], 1)
        self.assertEqual(self.approve("Emil")[0], 0)

    def test_rejection_and_tampering_block(self):
        self.lock()
        self.approve("Ada"), self.approve("Emil")
        b = json.loads(self.bounty.read_text())
        b["source"] = b["source"].replace("m * n", "m + n")
        self.bounty.write_text(json.dumps(b))
        self.assertIn("changed after locking", run("status", self.bounty)[1])

    @unittest.skipUnless(CAN_JUDGE, "needs bubblewrap and a non-root user")
    def test_submissions(self):
        self.lock()
        self.assertEqual(run("check", self.bounty, SOLUTIONS / "honest.lean")[0], 2)  # not reviewed yet
        self.approve("Ada"), self.approve("Emil")
        self.assertEqual(run("check", self.bounty, SOLUTIONS / "honest.lean")[0], 0)
        for name, reason in {
            "sorry": "sorryAx", "own_axiom": "brahmagupta", "weaker_definition": "different statement",
            "extra_hypothesis": "different statement", "skip_kernel": "kernel rejects",
        }.items():
            with self.subTest(name):
                status, text = run("check", self.bounty, SOLUTIONS / f"{name}.lean")
                self.assertEqual(status, 1)
                self.assertIn(reason, text)
                self.assertEqual(text.count("✗"), 1)


@unittest.skipUnless(MATHLIB, "set BOUNTYGATE_MATHLIB to a built project that depends on Mathlib")
class Mathlib(unittest.TestCase):
    def test_vet(self):
        self.assertIn("vacuous", codes(vet("mathlib_vacuous", project=MATHLIB), "blocker"))
        self.assertIn("division-by-zero", codes(vet("mathlib_div", project=MATHLIB), "warning"))
        r = vet("mathlib_cubes", project=MATHLIB)
        self.assertEqual(codes(r, "blocker") | codes(r, "warning"), set())

    @unittest.skipUnless(CAN_JUDGE, "needs bubblewrap and a non-root user")
    def test_check(self):
        with tempfile.TemporaryDirectory() as tmp:
            bounty = Path(tmp) / "b.json"
            problem, solution = PROBLEMS / "mathlib_cubes.lean", SOLUTIONS / "mathlib_cubes.lean"
            self.assertEqual(run("lock", problem, "-o", bounty, "--reviews", 0, "--project", MATHLIB)[0], 0)
            status, text = run("check", bounty, solution, "--project", MATHLIB)
            self.assertEqual(status, 0, text)


if __name__ == "__main__":
    unittest.main()
