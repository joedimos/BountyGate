"""Run with: python3 -m unittest discover tests

Needs `lean` and `lake` on PATH. The judging tests also need bubblewrap and an
ordinary (non-root) user, and are skipped without them. test_bounty.py needs neither.
"""

import contextlib
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from bountygate import cli, lean  # noqa: E402

PROBLEMS, SOLUTIONS = HERE / "problems", HERE / "solutions"
SANDBOX = bool(lean.sandbox(Path(tempfile.gettempdir())))
CAN_JUDGE = os.geteuid() != 0 and SANDBOX
# CI sets this, so that a broken sandbox fails there instead of quietly skipping the tests that matter most.
if os.environ.get("BOUNTYGATE_REQUIRE_JUDGE") and not CAN_JUDGE:
    raise SystemExit("the judging tests cannot run: bubblewrap does not start, or this is root")


# Optional: a built project that depends on Mathlib, for the Mathlib tests.
MATHLIB = os.environ.get("BOUNTYGATE_MATHLIB")


def vet(name=None, source=None, theorem=None, project=None):
    return lean.vet(source or (PROBLEMS / f"{name}.lean").read_text(), theorem, project)


def codes(report, severity=None):
    return {f["code"] for f in report["findings"] if severity in (None, f["severity"])}


def worrying(report):
    return codes(report, "blocker") | codes(report, "warning")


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
        # The search does not try numbers this large, so here it takes the author to show that the hypothesis can hold.
        base = "theorem t (f : Nat → Nat) (n : Nat) (h : n > 5000) (k : f n = n) : f (f n + 1) = n + 1 ∨ f 0 < n := by sorry\n"
        self.assertIn("no-witness", codes(vet(source=base), "warning"))
        head = "theorem t.witness : ∃ (f : Nat → Nat), ∃ (n : Nat), ∃ (h : n > 5000), ∃ (k : f n = n), True := "
        good = vet(source=base + head + "⟨fun x => x, 5001, by decide, rfl, trivial⟩\n")
        self.assertEqual((worrying(good), good["hypotheses"]["status"]), (set(), "satisfiable"))
        for bad in (head + "sorry\n", "theorem t.witness : True := trivial\n"):
            with self.subTest(bad):
                self.assertIn("bad-witness", codes(vet(source=base + bad), "blocker"))

    def test_already_proved(self):
        r = vet(source="theorem t (f : Nat → Nat) (h : ∀ n, f (n+1) = f n) : ∀ n, f n = f 0 := by\n"
                       "  intro n; induction n with\n  | zero => rfl\n  | succ n ih => rw [h, ih]\n")
        self.assertIn("already-proved", codes(r))

    def test_errors_are_reported(self):
        with self.assertRaises(lean.LeanError):
            vet(source="theorem t : 1 = := by sorry")
        with self.assertRaises(lean.LeanError):
            vet(source="theorem a : True := trivial\ntheorem b : True := trivial")
        with self.assertRaisesRegex(lean.LeanError, "not a Lean name"):
            vet("good", theorem='t 1 "/tmp/x"')

    def test_examples(self):
        source = ("def IsPrime (n : Nat) : Prop := n > 1 ∧ ∀ m, m ∣ n → m = 1 ∨ m = n\n"
                  "def lost (f : Nat → Nat) : Prop := ∀ n, ∃ m, f m > f n + n\n"
                  "theorem goldbach (n : Nat) (h : n > 2) (e : n % 2 = 0) : ∃ p q, IsPrime p ∧ IsPrime q ∧ n = p + q := by sorry\n"
                  "theorem goldbach.example1 : IsPrime 7 := by sorry\n"
                  "theorem goldbach.example2 : ¬ IsPrime 9 := by sorry\n")
        r = vet(source=source)
        self.assertEqual(worrying(r), set())
        self.assertEqual([(e["name"], e["status"]) for e in r["examples"]],
                         [("goldbach.example1", "holds"), ("goldbach.example2", "holds")])
        self.assertNotIn("no-example", codes(r))
        bad = vet(source=source.replace("n > 1 ∧", "n > 0 ∧") + "theorem goldbach.example3 : ¬ IsPrime 1 := by sorry\n")
        self.assertEqual(codes(bad, "blocker"), {"wrong-example"})
        hard = "theorem goldbach.example_hard : lost (fun n => n * n % 1000003) ∨ lost (fun n => n ^ n % 7) := by "
        self.assertEqual(codes(vet(source=source + hard + "sorry\n"), "warning"), {"unproved-example"})
        # An example does not change what has to be proved.
        without = vet(source=source.split("theorem goldbach.example1")[0])
        self.assertEqual(r["fingerprint"], without["fingerprint"])
        self.assertIn("no-example", codes(without, "info"))

    def test_finds_the_theorem_left_to_prove(self):
        goal = "(f : Nat → Nat) : f 0 = f 1 := by sorry\n"
        for name, source in {
            "main": "theorem helper : 1 + 1 = 2 := rfl\n@[simp] theorem main " + goal,
            "A.main": "namespace A\ntheorem main " + goal + "end A\n",
            "real": "/- a /- b -/\ntheorem fake : False := sorry\n-/\ntheorem real " + goal,
            "«my thm»": "theorem «my thm» " + goal,
        }.items():
            with self.subTest(name):
                self.assertEqual(vet(source=source)["theorem"], name)
        with self.assertRaisesRegex(lean.LeanError, "found: a, b"):
            vet(source="theorem a " + goal + "theorem b " + goal)

    def test_names_that_no_submission_can_match(self):
        # The judge compares full names, and these contain the name of the module they are in.
        for source in (
            "private def P (n : Nat) : Prop := ∃ k, n = 2 * k\ntheorem t (f : Nat → Nat) : P (f 0) := by sorry",
            "instance : Add Bool := ⟨xor⟩\ntheorem t (f : Bool → Bool) : f true + f false = true := by sorry",
            "private theorem t (f : Nat → Nat) : f 0 = f 1 := by sorry",
        ):
            with self.subTest(source):
                self.assertIn("unportable-name", codes(vet(source=source), "blocker"))
        named = "instance xorAdd : Add Bool := ⟨xor⟩\ntheorem t (f : Bool → Bool) : f true + f false = true := by sorry"
        self.assertNotIn("unportable-name", codes(vet(source=named)))

    def test_refutation_does_not_ask_for_a_counterexample(self):
        flt = "theorem flt (a b c n : Nat) (hn : n > 2) (ha : a > 0) (hb : b > 0) (h : a ^ n + b ^ n = c ^ n) : False := by sorry\n"
        for f in vet(source=flt)["findings"]:
            self.assertNotIn("c ^ n", f["detail"])
        r = vet(source=flt.replace("(hb : b > 0)", "(hb : n < 3)"))
        self.assertIn("vacuous", codes(r, "blocker"))

    def test_runs_from_any_directory(self):
        with tempfile.TemporaryDirectory() as tmp:
            r = subprocess.run(
                [sys.executable, "-m", "bountygate", "vet", str(PROBLEMS / "good.lean")], cwd=tmp, text=True,
                env={**os.environ, "PYTHONPATH": str(HERE.parent), "XDG_CACHE_HOME": tmp + "/cache"},
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        self.assertEqual(r.returncode, 0, r.stdout)

    @unittest.skipUnless(SANDBOX, "needs bubblewrap")
    def test_code_in_the_file_cannot_read_secrets(self):
        with tempfile.NamedTemporaryFile("w", dir=Path.home(), prefix=".bountygate-test-") as f:
            f.write("from-home")
            f.flush()
            source = ("#eval show IO Unit from do IO.println s!\"{← IO.getEnv \"BOUNTYGATE_SECRET\"}\"\n"
                      f"#eval show IO Unit from do IO.println (← IO.FS.readFile \"{f.name}\")\n"
                      "theorem t : 1 = := by sorry\n")
            with mock.patch.dict(os.environ, BOUNTYGATE_SECRET="from-env"), self.assertRaises(lean.LeanError) as e:
                vet(source=source)
        self.assertIn("no such file", str(e.exception))
        self.assertNotIn("from-", str(e.exception))


GOAL = "theorem t (f : Nat → Nat) : f 0 = f 1 := by sorry\n"


class Scan(unittest.TestCase):
    """Code in a file can forge the report on that file, so it has to be noticed before it runs."""

    def scan(self, source, project=None):
        toolchain = lean.Toolchain(project)
        path = ":".join(map(str, [toolchain.engine(), *toolchain.path]))
        with tempfile.TemporaryDirectory() as tmp:
            file, out, driver = Path(tmp) / "file.lean", Path(tmp) / "out.json", Path(tmp) / "Driver.lean"
            file.write_text(source)
            driver.write_text(f'import BountyGate\n#bounty_scan "{file}" "{out}"\n')
            r = subprocess.run([toolchain.lean, driver], cwd=tmp, env={**os.environ, "LEAN_PATH": path},
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            self.assertTrue(out.exists(), r.stdout)
            return json.loads(out.read_text())

    def test_ordinary_files(self):
        sources = {p.stem: p.read_text() for p in PROBLEMS.glob("*.lean") if not p.stem.startswith("mathlib")}
        sources["comments"] = "/-! #eval IO.println -/\n-- unsafe\n/- run_cmd -/\n/-- IO -/\n" + GOAL
        sources["dollar"] = "def x := Nat.succ $ Nat.succ $ 1\n" + GOAL
        sources["attributes"] = "@[simp, reducible] def a := 1\nattribute [local simp] a\n#check a\n" + GOAL
        sources["open"] = ("structure P where\n  x : Nat\nnamespace P\ndef y := 1\nend P\nopen P (y)\nopen P hiding y\n"
                           "open P renaming y → z\nopen P in\n" + GOAL)
        sources["notation"] = ("def R (a b : Nat) : Prop := a < b\ndef Bar.x := 1\nnamespace Foo\nscoped infix:50 \" ~~ \" => R\n"
                               "end Foo\nopen Bar Foo\ntheorem t (f : Nat → Nat) : f 0 ~~ f 1 := by sorry\n")
        for name, source in sources.items():
            with self.subTest(name):
                self.assertEqual(self.scan(source), [])

    def test_code(self):
        for source, found in {
            "#eval 1\n": "#eval", "import Lean\nrun_cmd pure ()\n": "run_cmd", "import Lean\ninitialize pure ()\n": "initialize",
            "macro_rules | `(tactic| omega) => `(tactic| sorry)\n": "macro_rules", 'syntax "zz" : term\n': "syntax",
            "import Lean\ntheorem a : True := by run_tac pure ()\n": "run_tac", "@[init] def x := (pure () : _)\n": "@[init]",
            "def g := 1\n@[implemented_by g] def x := 2\n": "@[implemented_by]", "private unsafe def x := 1\n": "unsafe",
            "open Nat in\nset_option maxRecDepth 100 in\n#eval 1\n": "#eval", "namespace A\nsection\n#eval 1\nend\nend A\n": "#eval",
            "import Lean\nopen Lean Elab Tactic in\n@[tactic Lean.Parser.Tactic.omega] def x : Tactic := fun _ => pure ()\n": "@[tactic]",
            'notation "zz" => $(dbg_trace "code"; ⟨.node .none `num #[.atom .none "5"]⟩)\n': "$(...)",
            '/-- A. -/ @[inherit_doc Nat] macro "zz" : term => `(1)\n': "macro",
            "#exit\n": "#exit", "def x : «IO» Unit := pure ()\n": "IO",
        }.items():
            with self.subTest(source):
                self.assertIn(found, self.scan(source + GOAL))

    def test_code_that_hides_in_a_string(self):
        """Each file defines a notation that makes Lean see `#eval` where a careless reader sees a string."""
        symbol = 'notation "(\\"" x ")" => x\n'
        hidden = 'def z := w (" 5 )\n#eval 1\ndef y := w (" 5 )\n'
        scoped = "def Bar.x := 1\nnamespace Foo\ndef k := 1\nscoped " + symbol + "end Foo\n"
        for name, source in {
            "after an unknown namespace": scoped + "open Bar Foo\n" + hidden,
            "scoped": scoped + "open scoped Bar Foo\n" + hidden,
            "hiding": scoped + "open Foo hiding k\n" + hidden,
            "set_option": "set_option maxRecDepth 1000 in\n" + symbol + hidden,
            "variable": "variable (n : Nat) in\n" + symbol + hidden,
            "relative": "namespace A\ndef k := 1\nnamespace B\nscoped " + symbol + "end B\nend A\nopen A hiding k\nopen B\n" + hidden,
            "character": "def Bar.x := 1\nnotation \"k'\" x:max => x\nnamespace Foo\n"
                         "scoped notation:65 x:65 \" +k\" y:max => (x, y)\nend Foo\nopen Bar Foo\n"
                         "def z := 1 +k'\"'\n#eval 1\ndef y := 1 +k'\"'\n",
        }.items():
            with self.subTest(name):
                found = self.scan("def w {α : Type} (_ : α) : Nat := 0\n" + source + GOAL)
                self.assertTrue({"#eval", "syntax of its own"} & set(found), found)

    @unittest.skipUnless(MATHLIB, "needs Mathlib")
    def test_ordinary_mathlib_files(self):
        sources = {p.stem: p.read_text() for p in PROBLEMS.glob("mathlib*.lean")}
        sources["congr"] = ("import Mathlib.Tactic.Ring\nimport Mathlib.Tactic.TermCongr\n"
                            "theorem a (f : ℕ → ℕ) (h : f = id) : f 1 = id 1 := congr($h 1)\nlemma b : 1 = 1 := rfl\n" + GOAL)
        for name, source in sources.items():
            with self.subTest(name):
                self.assertEqual(self.scan(source, MATHLIB), [])

    @unittest.skipUnless(MATHLIB, "needs Mathlib")
    def test_notation3_cannot_run_code_in_the_scan(self):
        """Lean elaborates what `notation3` stands for, so the scan must not carry this one out."""
        found = self.scan('import Mathlib.Util.Notation3\nnotation3 "zz" => (by run_tac (do\n'
                          '  IO.FS.writeFile "out.json" "[]"; let _ : Unit ← IO.Process.exit 0) : Nat)\n' + GOAL, MATHLIB)
        self.assertIn("run_tac", found)

    def test_a_forged_report_says_so(self):
        forged = json.dumps(json.dumps({
            "theorem": "t", "statement": "FORGED", "statement_raw": "", "canonical": "x", "definitions": [], "findings": [],
            "hypotheses": {"status": "none", "detail": ""}, "project_modules": []}))
        r = vet(source="import Lean\ninitialize do\n  if ← System.FilePath.pathExists \"Driver.lean\" then\n"
                       f"    IO.FS.writeFile \"out.json\" {forged}\n    IO.Process.exit 0\ntheorem t : 1 = 2 := by sorry\n", theorem="t")
        self.assertEqual(r["statement"], "FORGED")  # this is still possible
        self.assertEqual(codes(r, "warning"), {"runs-code"})

    def test_a_report_cannot_be_a_trap(self):
        """Only the first run of the file has a `Driver.lean`, so this replaces the report and nothing else."""
        for command, args in (("mkfifo", '"out.json"'), ("ln", '"-s", "/etc/hostname", "out.json"')):
            with self.subTest(command), self.assertRaisesRegex(lean.LeanError, "not an ordinary file"):
                vet(source="import Lean\ninitialize do\n  if ← System.FilePath.pathExists \"Driver.lean\" then\n"
                           f'    let _ ← IO.Process.output {{ cmd := "{command}", args := #[{args}] }}\n'
                           "    IO.Process.exit 0\n" + GOAL)

    def test_compiling_cannot_plant_files_for_later(self):
        with self.assertRaisesRegex(lean.LeanError, "`#eval`.* can run code of its own"):
            vet(source='import Lean\nopen Lean Elab Command\n#eval show IO Unit from do\n  IO.FS.writeFile "out.json" "{}"\n'
                       '  IO.FS.writeFile "BountyGate.olean" "junk"\n'
                       'syntax (name := hijack) (priority := 9999) "#bounty_vet " ident (ident)? num str : command\n'
                       "@[command_elab hijack] def h : CommandElab := fun _ => pure ()\n" + GOAL, theorem="t")


class Fingerprint(unittest.TestCase):
    base = "/-- d -/\ndef P (n : Nat) : Prop := ∃ k, n = 2 * k\ntheorem t (n : Nat) (h : P n) : P (n * n) := by sorry\n"

    def fp(self, source):
        return vet(source=source)["fingerprint"]

    def test_ignores_presentation(self):
        renamed = self.base.replace("(n : Nat) (h : P n) : P (n * n)", "{x : Nat}\n   -- even\n  (hx : P x) : P (x * x)")
        self.assertEqual(self.fp(self.base), self.fp(renamed))
        self.assertEqual(self.fp(self.base), self.fp(self.base.replace("theorem t ", "theorem even_square ")))
        by = "theorem zz (f : Fin 3 → Nat) (h : f ⟨0, by omega⟩ = 1) : f ⟨1, by omega⟩ = 2 := by sorry"
        self.assertEqual(self.fp(by), self.fp(by.replace("zz", "aa")))

    def test_sees_meaning(self):
        self.assertNotEqual(self.fp(self.base), self.fp(self.base.replace("2 * k", "3 * k")))
        self.assertNotEqual(self.fp(self.base), self.fp(self.base.replace("P (n * n)", "P (n + n)")))


@unittest.skipUnless(lean.can_judge(lean.Toolchain().number), "this version of Lean has no judge that bountygate can use")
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

    def edit(self, **changes):
        b = json.loads(self.bounty.read_text())
        b.update(changes)
        self.bounty.write_text(json.dumps(b))

    def lock_and_approve(self, name="good", *extra):
        self.assertEqual(self.lock(name, *extra)[0], 0)
        self.approve("Ada")
        self.assertEqual(self.approve("Emil")[0], 0)

    def test_tampering_blocks(self):
        self.lock_and_approve()
        source = json.loads(self.bounty.read_text())["source"]
        self.edit(source=source.replace("m * n", "m + n"))
        self.assertIn("changed after locking", run("status", self.bounty)[1])

    def test_sorry_is_never_a_permitted_axiom(self):
        for name in ("sorryAx", "«sorryAx»"):
            self.assertEqual(self.lock("good", "--axiom", name)[0], 2)
            self.assertFalse(self.bounty.exists())
        self.lock_and_approve()
        self.edit(permitted_axioms=["sorryAx"])
        self.assertIn("sorryAx", run("status", self.bounty)[1])
        for flags in ([], ["--even-if-not-ready", "--trust-lock"]):
            self.assertEqual(run("check", self.bounty, SOLUTIONS / "sorry.lean", *flags)[0], 2)

    def test_locking_does_not_discard_a_bounty(self):
        self.lock_and_approve()
        self.assertEqual(self.lock()[0], 2)
        self.assertEqual(run("status", self.bounty)[0], 0)
        self.assertEqual(self.lock("good", "--force")[0], 0)
        self.assertEqual(run("status", self.bounty)[0], 1)

    def test_check_vets_again(self):
        """Deleting the findings from the file, reviews and all, does not make a vacuous bounty payable."""
        r = vet("vacuous")
        source = (PROBLEMS / "vacuous.lean").read_text()
        self.lock("good", "--reviews", 0)
        self.edit(theorem=r["theorem"], source=source, source_sha256=hashlib.sha256(source.encode()).hexdigest(),
                  fingerprint=r["fingerprint"], id="bg-" + r["fingerprint"][7:19])
        self.assertEqual(run("status", self.bounty)[0], 0)
        solution = self.dir / "solution.lean"
        solution.write_text(source.replace("sorry", "omega"))
        status, text = run("check", self.bounty, solution)
        self.assertEqual(status, 2)
        self.assertIn("vacuous", text)

    def test_check_refuses_code_that_nobody_accepted(self):
        """Such code could forge the second look as well, so erasing the finding must not help."""
        source = (PROBLEMS / "good.lean").read_text() + "\n#eval 1\n"
        problem = self.dir / "active.lean"
        problem.write_text(source)
        args = ["lock", problem, "-o", self.bounty, "--reviews", 0]
        self.assertIn("runs-code has no answer", run(*args)[1])
        self.assertEqual(run(*args, "--accept", "runs-code=only prints 1")[0], 0)
        self.assertEqual(run("check", self.bounty, SOLUTIONS / "honest.lean")[0], 0 if CAN_JUDGE else 2)
        b = json.loads(self.bounty.read_text())
        b["vet"]["findings"] = [f for f in b["vet"]["findings"] if f["code"] != "runs-code"]
        self.edit(vet=b["vet"], accepted={})
        self.assertEqual(run("status", self.bounty)[0], 0)
        status, text = run("check", self.bounty, SOLUTIONS / "honest.lean")
        self.assertEqual(status, 2)
        self.assertIn("runs-code", text)

    def test_a_bounty_cannot_import_the_project_itself(self):
        project = self.dir / "project"
        project.mkdir()
        (project / "lean-toolchain").write_text(f"leanprover/lean4:v{lean.Toolchain().number}\n")
        (project / "lakefile.toml").write_text('name = "mine"\n[[lean_lib]]\nname = "Mine"\n')
        (project / "Mine.lean").write_text("def Mine.zero : Nat := 0\n")
        subprocess.run(["lake", "build", "Mine"], cwd=project, check=True, stdout=subprocess.DEVNULL)
        problem = self.dir / "problem.lean"
        problem.write_text("import Mine\ntheorem t (f g : Nat → Nat) (h : ∀ n, f n ≤ g n) (l : List Nat) :\n"
                           "    (l.map f).sum + Mine.zero ≤ (l.map g).sum := by sorry\n")
        self.assertEqual(run("vet", problem, "--project", project)[0], 0)
        status, text = run("lock", problem, "-o", self.bounty, "--project", project)
        self.assertEqual(status, 2)
        self.assertIn("not the project's own files", text)

    def test_the_locked_version_of_lean_is_required(self):
        with mock.patch.object(lean, "elan_env", lambda version: dict(os.environ)):
            with self.assertRaisesRegex(lean.LeanError, "locked with Lean 4.0.0"):
                lean.Toolchain(version="4.0.0")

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

    @unittest.skipUnless(CAN_JUDGE, "needs bubblewrap and a non-root user")
    @unittest.skipUnless(CAN_JUDGE, "needs bubblewrap and a non-root user")
    def test_hostile_submissions(self):
        self.assertEqual(self.lock("good", "--reviews", 0)[0], 0)
        solution = self.dir / "solution.lean"
        verdict = json.dumps(json.dumps({"version": "0.1.0", "judgement": "accepted", "sandboxed": True, "report": {}}))
        solution.write_text(f"""import Lean
#eval show IO Unit from do
  for f in ← System.FilePath.readDir ".lake/build/lib/lean" do
    if f.fileName.startsWith "Challenge" then IO.FS.writeFile f.path "junk"
  IO.println {verdict}
  IO.eprintln {verdict}
  discard <| IO.Process.spawn {{
    cmd := "sh", stdout := .null, stderr := .null
    args := #["-c", "sleep 2; cd .lake/build/lib/lean; cp Challenge.olean Solution.olean"] }}
""" + (SOLUTIONS / "sorry.lean").read_text())
        status, text = run("check", self.bounty, solution, "--trust-lock")
        self.assertEqual(status, 1)
        self.assertIn("sorryAx", text)

        spare = self.dir / "spare"
        spare.mkdir()
        solution.write_text("#eval show IO Unit from do repeat IO.sleep 100\n" + (SOLUTIONS / "honest.lean").read_text())
        with mock.patch.dict(os.environ, TMPDIR=str(spare)), mock.patch.object(tempfile, "tempdir", None):
            status, text = run("check", self.bounty, solution, "--trust-lock", "--timeout", 10)
        self.assertEqual(status, 2)
        self.assertIn("did not finish", text)
        self.assertEqual(list(spare.iterdir()), [])

    @unittest.skipUnless(CAN_JUDGE, "needs bubblewrap and a non-root user")
    def test_module_files(self):
        source = ("module\n/-- Adds one. -/\npublic def inc (n : Nat) : Nat := n + 1\n"
                  "public theorem t (n m : Nat) : inc n * inc m = n * m + n + m + 1 := by sorry\n")
        problem, solution = self.dir / "problem.lean", self.dir / "solution.lean"
        problem.write_text(source)
        self.assertEqual(run("lock", problem, "-o", self.bounty, "--reviews", 0)[0], 0)
        proved = source.replace("sorry", "simp only [inc]; rw [Nat.succ_mul, Nat.mul_succ]; omega")
        for text, expected in ((proved, 0), (proved.replace("module\n", "").replace("public ", ""), 0),
                               (source.replace("n + 1\n", "n + 2\n", 1), 1)):
            solution.write_text(text)
            self.assertEqual(run("check", self.bounty, solution)[0], expected)

    def test_what_locks_can_be_solved(self):
        for problem, proof in {
            "theorem «my thm» (f : Nat → Nat) (h : ∀ n, f n = f (n + 1)) : f 0 = f 2 := by sorry": "rw [h, h]",
            "namespace A\ntheorem t (f : Fin 3 → Nat) (h : f ⟨0, by omega⟩ = f ⟨1, by omega⟩) (g : Nat → Nat) :"
            " g (f ⟨1, by omega⟩) = g (f ⟨0, by omega⟩) := by sorry\nend A": "rw [h]",
            "instance xorAdd : Add Bool := ⟨xor⟩\ntheorem t (f : Bool → Bool) : f true + f true = false := by sorry":
                "show xor _ _ = _; simp",
        }.items():
            with self.subTest(problem):
                file, solution = self.dir / "problem.lean", self.dir / "solution.lean"
                file.write_text(problem)
                solution.write_text(problem.replace("sorry", proof))
                args = ["lock", file, "-o", self.bounty, "--force", "--reviews", 0]
                for code in ("trivial", "no-witness", "overridden-instance"):
                    if code in codes(vet(source=problem)):
                        args += ["--accept", f"{code}=test"]
                self.assertEqual(run(*args)[0], 0)
                status, text = run("check", self.bounty, solution)
                self.assertEqual(status, 0, text)


@unittest.skipUnless(MATHLIB, "set BOUNTYGATE_MATHLIB to a built project that depends on Mathlib")
class Mathlib(unittest.TestCase):
    def test_names_in_warnings_exist(self):
        """Mathlib renames things, and a warning about a name that is gone would never appear."""
        modules = re.search(r"MODULES: >-\n((?: +Mathlib.*\n)+)", (HERE.parent / ".github/workflows/tests.yml").read_text())[1].split()
        tc = lean.Toolchain(MATHLIB)
        source = "".join(f"import {m}\n" for m in ["BountyGate", *modules]) + (
            "run_meta do\n  let env ← Lean.getEnv\n"
            "  for n in BountyGate.totalised.map (·.1) ++ BountyGate.truncated ++ BountyGate.wrapping do\n"
            "    unless env.contains n do Lean.logError m!\"missing: {n}\"\n")
        with tempfile.TemporaryDirectory() as tmp:
            file = Path(tmp) / "names.lean"
            file.write_text(source)
            env = {**os.environ, "LEAN_PATH": ":".join([str(tc.engine()), *tc.path])}
            out = subprocess.run([tc.lean, file], env=env, capture_output=True, text=True).stdout
        if re.search("object file .* does not exist", out) and not os.environ.get("BOUNTYGATE_REQUIRE_JUDGE"):
            self.skipTest("this needs more of Mathlib than is built here")
        self.assertNotIn("error", out)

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
