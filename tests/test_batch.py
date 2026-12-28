"""Vetting many files and presenting the results, with Lean itself replaced. The last class needs Lean."""

import contextlib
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

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE)]

from bountygate import action, batch, cli, lean, limits

HOSTILE = "x|`y`\n::error::pwned @octocat <img src=x> [a](http://b)"


def finding(code="false", severity="blocker", message="m", detail=""):
    return {"code": code, "severity": severity, "message": message, "detail": detail}


def report(theorem="t", *findings, fingerprint="sha256:1", **more):
    return {"theorem": theorem, "line": 3, "findings": list(findings), "fingerprint": fingerprint, "sandboxed": True, **more}


class Folder(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name).resolve()
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(self.dir)

    def write(self, *names, text=""):
        for name in names:
            Path(name).parent.mkdir(parents=True, exist_ok=True)
            Path(name).write_text(text or name)

    def run_with(self, answers, *args):
        """Run a command where vetting the file `name` gives `answers[name]`."""
        def vet_all(source, *_):
            found = answers[source]
            if isinstance(found, Exception):
                raise found
            return found
        out = io.StringIO()
        toolchain = mock.Mock(number="4.37.1")
        with mock.patch.object(lean, "Toolchain", return_value=toolchain), mock.patch.object(lean, "vet_all", vet_all), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            status = cli.main(["batch", *args])
        return status, out.getvalue()


class Batch(Folder):
    def test_which_files(self):
        self.write("b.lean", "a/c.lean", "a/notes.md", ".lake/x.lean", "a/.hidden/y.lean", "lakefile.lean", "a/.z.lean")
        self.assertEqual([str(f) for f in batch.collect(["."])], ["b.lean", "a/c.lean"])
        self.assertEqual([str(f) for f in batch.collect(["a", "a/c.lean", "lakefile.lean"])], ["a/c.lean", "lakefile.lean"])
        with self.assertRaises(lean.LeanError):
            Path("empty").mkdir()
            batch.collect(["empty"])

    def test_exit_codes(self):
        good, warned, bad = [report()], [report("t", finding("no-witness", "warning"))], [report("t", finding())]
        self.write("a", "b")
        for answers, fail_on, status in (
            ((good, good), "blocker", 0), ((good, warned), "blocker", 0), ((good, warned), "warning", 1),
            ((good, bad), "blocker", 1), ((good, bad), "never", 0), ((good, lean.LeanError("no")), "blocker", 2),
            ((bad, [{"theorem": "u", "error": "time"}]), "blocker", 2), (([], []), "blocker", 0),
        ):
            with self.subTest(answers=answers, fail_on=fail_on):
                self.assertEqual(self.run_with(dict(zip("ab", answers)), "a", "b", "--fail-on", fail_on)[0], status)

    def test_what_it_says(self):
        self.write("a", "b", "c", "d")
        answers = {"a": [report("one", finding("no-witness", "warning"), finding()), report("two", fingerprint="sha256:2")],
                   "b": lean.LeanError("does not compile"), "c": [report("three", fingerprint="sha256:2")], "d": []}
        _, text = self.run_with(answers, "a", "b", "c", "d", "--json", "out.json")
        self.assertIn("✗ a:3  one  false, no-witness", text)
        self.assertIn("✓ a:3  two  clean", text)
        self.assertIn("? b    does not compile", text)
        self.assertIn("the same statement as a:3", text)
        self.assertIn("3 statements in 4 files: 2 clean, 1 blocked, 1 could not be vetted, 1 file with nothing to prove", text)
        saved = json.loads(Path("out.json").read_text())
        self.assertEqual(saved["summary"], {"files": 4, "files_with_nothing_to_prove": 1, "statements": 3,
                                            "clean": 2, "warnings": 0, "blocked": 1, "error": 1})
        self.assertEqual([r["file"] for r in saved["results"]], ["a", "a", "b", "c"])
        self.assertEqual(json.loads(self.run_with(answers, "a", "--json", "-")[1])["summary"]["blocked"], 1)
        self.run_with(answers, "a", "b", "c", "d", "--markdown", "out.md")
        text = Path("out.md").read_text()
        self.assertIn("- `c:3` and `a:3`", text)
        self.assertIn("| ✗ | `one`<br>`a:3` | ! **no-witness**: `m`<br>✗ **false**: `m` |", text)
        self.assertLess(text.index("`one`"), text.index("could not be vetted: `does not compile`"))

    def test_hostile_text(self):
        """Names and messages can contain anything, and must not become commands, links, mentions or table cells."""
        self.write("a")
        answers = {"a": [report(HOSTILE, finding(message=HOSTILE, detail=HOSTILE))]}
        _, text = self.run_with(answers, "a", "--github", "--markdown", "out.md")
        lines = text.splitlines()
        token = lines[0].split("::")[2]
        end = lines.index(f"::{token}::")
        self.assertGreater(len(token), 20)
        self.assertTrue(all(token not in line for line in lines[1:end]))
        self.assertEqual([line[:23] for line in lines[end + 1:]], ["::error file=a,line=3,t"])
        table = [line for line in Path("out.md").read_text().splitlines() if line.startswith("| ✗")]
        self.assertEqual(len(table), 1)
        self.assertEqual(len([i for i, c in enumerate(table[0]) if c == "|" and table[0][i - 1] != "\\"]), 4)
        for word in ("@octocat", "<img", "[a]"):
            before = table[0].split(word)[0]
            self.assertEqual(before.count("``") % 2, 1, word)  # inside a code span each time

    def test_code_spans(self):
        self.assertEqual(batch.code_span("a `b` ``c``"), "``` a `b` ``c`` ```")
        self.assertEqual(batch.code_span("a|b\n c"), "`a\\|b c`")
        self.assertEqual(batch.code_span(""), "")

    def test_a_long_report_fits_in_a_comment(self):
        many = [{"file": "f", "verdict": "blocked", **report(f"t{i}", finding(message="m" * 400, detail="d" * 400))} for i in range(500)]
        text = batch.markdown({"summary": {"files": 1, "files_with_nothing_to_prove": 0, "statements": 500, "clean": 0,
                                           "warnings": 0, "blocked": 500, "error": 0}, "results": many})
        self.assertLess(len(text), 65_536)
        shown = text.count("| ✗ |")
        self.assertGreater(shown, 50)
        self.assertIn(f"… and {500 - shown} more", text)


class Action(Folder):
    def setUp(self):
        super().setUp()
        env = {"GITHUB_OUTPUT": "output", "GITHUB_STEP_SUMMARY": "summary", "RUNNER_TEMP": str(self.dir)}
        patch = mock.patch.dict(os.environ, env)
        patch.start()
        self.addCleanup(patch.stop)

    def find(self, *paths):
        with contextlib.redirect_stdout(io.StringIO()):
            action.find("list", list(paths))
        return [os.fsdecode(x) for x in Path("list").read_bytes().split(b"\0") if x]

    def test_only_changed_files(self):
        self.write("src/a.lean", "src/$(touch pwned).lean", "src/-x.lean", "c.lean")
        self.assertEqual(len(self.find(".")), 4)
        Path("list.changed").write_text("src/$(touch pwned).lean\nREADME.md\ngone.lean\nc.lean\n")
        self.assertEqual(self.find("."), ["c.lean", "src/$(touch pwned).lean"])
        self.assertEqual(self.find("src"), ["src/$(touch pwned).lean"])
        Path("list.changed").write_text("README.md\n")
        self.assertEqual(self.find("."), [])

    def test_vet(self):
        self.write("a", "-b")
        Path("list").write_bytes(b"a\0-b")
        with mock.patch.object(cli, "main", wraps=cli.main) as main:
            def run():
                return action.vet("list", ["--fail-on", "never"])
            with mock.patch.object(lean, "Toolchain", return_value=mock.Mock(number="4")), \
                    mock.patch.object(lean, "vet_all", lambda source, *_: [report("t", finding())]), \
                    contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(run(), 0)
            self.assertEqual(main.call_args.args[0][-2:], ["a", "-b"])
        self.assertIn("blocked=2\n", Path("output").read_text())
        self.assertIn("2 blocked", Path("summary").read_text())

    def test_nothing_to_vet(self):
        Path("list").write_bytes(b"")
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(action.vet("list", []), 0)
        self.assertEqual(Path("output").read_text(), "blocked=0\n")


@unittest.skipUnless(Path("/proc/self/status").exists(), "needs Linux")
class Limits(unittest.TestCase):
    EATER = "import time\nx = []\nwhile True: x.append(bytearray(20_000_000)); time.sleep(0.01)"

    def test_memory(self):
        with self.assertRaises(limits.TooMuchMemory):
            limits.run([sys.executable, "-c", self.EATER], 60, 0.3 * limits.GB)

    def test_memory_of_a_grandchild_that_left(self):
        with self.assertRaises(limits.TooMuchMemory):
            limits.run(["sh", "-c", f"setsid {sys.executable} -c '{self.EATER}' & wait"], 60, 0.3 * limits.GB)

    def test_time_with_a_grandchild_that_holds_the_output(self):
        with self.assertRaises(subprocess.TimeoutExpired):
            limits.run(["sh", "-c", "sleep 60 & wait"], 0.5, stdout=subprocess.PIPE)

    def test_a_program_that_behaves(self):
        done = limits.run(["sh", "-c", "echo hi; exit 3"], 60, limits.GB, stdout=subprocess.PIPE)
        self.assertEqual((done.returncode, done.stdout), (3, b"hi\n"))

    def test_the_machine(self):
        self.assertGreater(limits.machine_memory(), 2**28)


@unittest.skipUnless(shutil.which("lean"), "needs Lean")
class WithLean(Folder):
    def test_a_folder(self):
        problems = HERE / "problems"
        for name in ("good", "vacuous"):
            shutil.copy(problems / f"{name}.lean", self.dir)
        self.write("two.lean", text="theorem a : 1 = 2 := by sorry\ntheorem b (f : Nat → Nat) (h : ∀ x, f (f x) = x + 1) : "
                                    "f 0 = 1 ∨ f 1 = 5 := by sorry\ntheorem done : 1 = 1 := rfl\n")
        self.write("definitions.lean", text="def two := 2\n")
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            status = cli.main(["batch", ".", "--json", "out.json"])
        self.assertEqual(status, 1, out.getvalue())
        got = {(r["file"], r["line"]): (r["theorem"], r["verdict"]) for r in json.loads(Path("out.json").read_text())["results"]}
        self.assertEqual(got[("two.lean", 1)], ("a", "blocked"))
        self.assertEqual(got[("two.lean", 2)][0], "b")
        self.assertEqual({r[0] for r in got}, {"good.lean", "two.lean", "vacuous.lean"})
        self.assertEqual(len(got), 4)

    def test_memory_limit(self):
        self.write("hog.lean", text="theorem t (f : Nat → Nat) (h : f 0 = 1) : f 1 = f 0 + 1 := by sorry\n#eval show IO Unit from do\n"
                                    "  let mut a : Array ByteArray := #[]\n  for i in [0:3000] do\n"
                                    "    a := a.push (ByteArray.mk (Array.replicate 1000000 (UInt8.ofNat i)))\n  IO.println a.size\n")
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            status = cli.main(["vet", "hog.lean", "--memory", "1.5"])
        self.assertEqual(status, 2)
        self.assertIn("more than 1.5 GB", out.getvalue())


if __name__ == "__main__":
    unittest.main()
