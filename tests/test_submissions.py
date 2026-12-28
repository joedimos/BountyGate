"""Seals, the log of submissions, and signed verdicts. Lean itself is replaced."""

import datetime as dt
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE)]

from bountygate import bounty, lean, submissions
from test_bounty import example, report, review, run

START = dt.datetime(2030, 1, 1, 12, tzinfo=dt.timezone.utc)
PROOF = "theorem t (f : Nat → Nat) : f 0 = f 1 := by magic\n"


class Case(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name)
        self.path, self.log = self.dir / "b.json", self.dir / "b.log.jsonl"
        self.publish()
        self.time = START
        clock = mock.patch.object(submissions, "now", lambda: self.time)
        clock.start()
        self.addCleanup(clock.stop)

    def publish(self, **changes):
        bounty.save(self.path, review(review(example(**changes), "Ada"), "Emil"))

    def later(self, **delta):
        self.time += dt.timedelta(**delta)

    def ok(self, *args, status=0):
        got, text = run(*args)
        self.assertEqual(got, status, text)
        return text

    def refused(self, why, *args):
        self.assertIn(why, self.ok(*args, status=2))

    def seal(self, who, text=PROOF, submit=True):
        solution, secret = self.dir / f"{who}.lean", self.dir / f"{who}.seal"
        solution.write_text(text)
        value = self.ok("seal", self.path, solution, "--by", who, "-o", secret).splitlines()[0]
        if submit:
            self.ok("submit", self.path, value, "--by", who)
        return value

    def reveal(self, who, accepted=True, status=None, *args):
        with mock.patch.object(lean, "vet", return_value=report()), mock.patch.object(lean, "compare", return_value={
                "accepted": accepted, "sandboxed": True, "kernels": ["Lean"], "reasons": []}):
            return self.ok("reveal", self.path, self.dir / f"{who}.lean", self.dir / f"{who}.seal", *args,
                           status=(0 if accepted else 1) if status is None else status)


class Submissions(Case):
    def test_the_first_seal_wins_even_if_it_is_opened_last(self):
        self.seal("Ada", PROOF + "-- mine")
        self.later(hours=1)
        self.seal("Emil")
        self.later(days=1)
        self.assertIn("Emil is ahead with seal 3, but these earlier seals can still be opened: 2", self.reveal("Emil"))
        self.assertIn("Emil is ahead", self.ok("submissions", self.path, status=1))
        self.later(days=1)
        self.assertIn("WINNER: Ada, with seal 2", self.reveal("Ada"))
        self.assertIn("WINNER: Ada", self.ok("submissions", self.path))

    def test_a_rejected_or_expired_seal_does_not_hold_up_the_next(self):
        self.seal("Ada")
        self.later(days=10)
        self.seal("Emil")
        self.reveal("Emil")
        self.later(days=5)
        now = json.loads(self.ok("submissions", self.path, "--json"))
        self.assertEqual((now["winner"]["by"], now["final"]), ("Emil", True))
        self.assertEqual([r["state"] for r in now["submissions"]], ["expired", "accepted"])
        self.assertIn("could only be opened until", self.reveal("Ada", status=2))
        self.log.unlink()
        self.seal("Kurt")
        (self.dir / "Emil.seal").unlink()
        self.seal("Emil")
        self.reveal("Emil")
        self.assertIn("WINNER: Emil", self.reveal("Kurt", accepted=False))
        self.assertIn("opened already", self.reveal("Kurt", status=2))

    def test_somebody_elses_seal_is_no_use(self):
        value = self.seal("Ada", submit=False)
        self.ok("submit", self.path, value, "--by", "Eve")  # saw the seal on its way, and was quicker
        self.assertIn("no such seal from Ada", self.reveal("Ada", status=2))
        self.ok("submit", self.path, value, "--by", "Ada")
        self.assertIn("in the log already", self.ok("submit", self.path, value, "--by", " ADA", status=2))
        shutil.copy(self.dir / "Ada.lean", self.dir / "Eve.lean")
        kept = json.loads((self.dir / "Ada.seal").read_text())
        (self.dir / "Eve.seal").write_text(json.dumps({**kept, "by": "Eve"}))
        self.assertIn("no such seal from Eve", self.reveal("Eve", status=2))
        self.assertIn("Ada is ahead", self.reveal("Ada"))

    def test_what_a_seal_is_bound_to(self):
        self.seal("Ada")
        (self.dir / "Ada.lean").write_text(PROOF + " ")
        self.assertIn("not the solution that was sealed", self.reveal("Ada", status=2))
        (self.dir / "Ada.lean").write_bytes(PROOF.replace("\n", "\r\n").encode())  # what a mail program may do
        self.publish(reveal_days=3)
        self.assertIn("other terms", self.reveal("Ada", status=2))
        self.publish()
        self.reveal("Ada")
        for broken in ("[]", "{}", "x", '{"terms": 1, "by": 2, "solution_sha256": 3, "secret": 4}'):
            (self.dir / "Ada.seal").write_text(broken)
            self.assertNotIn("bug", self.reveal("Ada", status=2))

    def test_the_secret_file(self):
        first = self.seal("Ada", submit=False)
        self.assertEqual((self.dir / "Ada.seal").stat().st_mode & 0o777, 0o600)
        self.refused("already exists", "seal", self.path, self.dir / "Ada.lean", "--by", "Ada", "-o", self.dir / "Ada.seal")
        (self.dir / "Ada.seal").unlink()
        self.assertNotEqual(self.seal("Ada", submit=False), first)  # so nobody can test a guess

    def test_deadline_and_days(self):
        self.publish(deadline="2030-01-02T23:59:59Z", reveal_days=2)
        self.seal("Ada")
        self.later(days=1, hours=11)
        self.seal("Emil")
        self.later(hours=1)
        value = self.seal("Kurt", submit=False)
        self.refused("the deadline was 2030-01-02T23:59:59Z", "submit", self.path, value, "--by", "Kurt")
        self.reveal("Emil")  # showing the proof may take longer than the deadline
        self.assertIn("deadline: 2030-01-02", self.ok("status", self.path))
        self.assertIn("WINNER: Ada", self.reveal("Ada"))

    def test_lock_with_a_deadline(self):
        source, out = self.dir / "p.lean", self.dir / "new.json"
        source.write_text(PROOF)
        with mock.patch.object(lean, "vet", return_value=report()):
            for text in ("2029-12-31", "soon", "2030-02-30"):
                self.assertNotIn("bug", self.ok("lock", source, "-o", out, "--deadline", text, status=2))
            self.ok("lock", source, "-o", out, "--deadline", "2030-06-30", "--reveal-days", "5")
        b = bounty.load(out)
        self.assertEqual((b["deadline"], b["reveal_days"]), ("2030-06-30T23:59:59Z", 5))
        with mock.patch.object(lean, "vet", return_value=report()):
            self.refused("at most 365", "lock", source, "-o", out, "--force", "--reveal-days", "366")
        bounty.save(out, {**b, "reveal_days": 10**12})
        self.refused("at most 365", "status", out)
        self.assertNotEqual(bounty.terms(b), bounty.terms({**b, "reveal_days": 6}))

    def test_only_a_ready_bounty_takes_seals(self):
        value = self.seal("Ada", submit=False)
        bounty.save(self.path, example())
        self.refused("not ready", "submit", self.path, value, "--by", "Ada")
        self.assertFalse(self.log.exists())
        self.publish()
        for bad in ("", "sha256:12", value.upper()):
            self.refused("not a seal", "submit", self.path, bad, "--by", "Ada")
        for nobody in ("", " \u200b"):
            self.refused("name", "submit", self.path, value, "--by", nobody)
            self.refused("name", "seal", self.path, self.dir / "Ada.lean", "--by", nobody, "-o", self.dir / "x")

    def test_every_change_to_the_log_shows(self):
        for who in ("Ada\u2028x", "Emil", "Kurt"):
            self.seal(who)
            self.later(minutes=1)
        self.reveal("Emil", accepted=False)
        text = self.log.read_text(encoding="utf-8")
        lines = text.split("\n")[:-1]
        self.assertEqual(len(lines), 5)
        changed = [text.replace("Kurt", "Eve"), text.replace("false", "true"), text.replace("12:01", "12:00"),
                   *("\n".join(lines[:i] + lines[i + 1:]) for i in range(4)),
                   "\n".join([lines[0], lines[2], lines[1], *lines[3:]]), text + lines[-1], text + "{}\n", text + "\n\n[]", "x", ""]
        for i, new in enumerate(changed):
            with self.subTest(i):
                self.log.write_text(new, encoding="utf-8")
                self.assertNotIn("bug", self.ok("submissions", self.path, status=2))
        self.log.write_text(text.rstrip("\n"), encoding="utf-8")  # an editor may do that, and it means the same
        self.seal("Paul")
        self.assertEqual(len(submissions.Log(self.log).entries), 6)

    def test_another_kind_of_log(self):
        submissions.Log(self.log).add("open", schema="other/1", bounty="x", terms=bounty.terms(bounty.load(self.path)))
        self.refused("not a log of submissions", "submissions", self.path)

    def test_a_receipt_shows_a_log_that_was_written_anew(self):
        self.seal("Ada")
        receipt = submissions.Log(self.log).head
        self.seal("Emil")
        self.ok("submissions", self.path, "--receipt", receipt, status=1)
        self.log.unlink()
        for who in ("Emil", "Ada"):
            (self.dir / f"{who}.seal").unlink()
            self.seal(who)
        self.refused("was rewritten", "submissions", self.path, "--receipt", receipt)

    def test_a_clock_that_goes_back(self):
        self.seal("Ada")
        self.later(hours=-1)
        self.refused("clock", "submit", self.path, self.seal("Emil", submit=False), "--by", "Emil")

    def test_many_at_once(self):
        solution = self.dir / "s.lean"
        solution.write_text(PROOF)

        def one(i):
            command = [sys.executable, "-m", "bountygate"]
            env = {**os.environ, "PYTHONPATH": str(HERE.parent)}
            value = subprocess.run([*command, "seal", self.path, solution, "--by", f"P{i}", "-o", self.dir / f"{i}.seal"],
                                   env=env, capture_output=True, text=True, check=True).stdout.strip()
            return subprocess.run([*command, "submit", self.path, value, "--by", f"P{i}"], env=env, capture_output=True).returncode
        with ThreadPoolExecutor(8) as pool:
            self.assertEqual(set(pool.map(one, range(12))), {0})
        self.assertEqual(len(submissions.Log(self.log).entries), 13)

    def test_times(self):
        for text, shown in {"2030-12-31": "2030-12-31T23:59:59Z", "2030-12-31T18:00Z": "2030-12-31T18:00:00Z",
                            "2030-12-31T18:00+02:00": "2030-12-31T16:00:00Z", "2030-12-31T18:00": "2030-12-31T18:00:00Z"}.items():
            self.assertEqual(submissions.show_time(submissions.read_time(text)), shown)


@unittest.skipUnless(shutil.which("ssh-keygen"), "needs ssh-keygen")
class Verdicts(Case):
    def setUp(self):
        super().setUp()
        for who in ("judge", "other"):
            subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-C", "", "-f", str(self.dir / who)], check=True)
        self.signers, self.others = self.dir / "signers", self.dir / "others"
        for file, who in ((self.signers, "judge"), (self.others, "other")):
            file.write_text(f"{who}@example.com {(self.dir / f'{who}.pub').read_text()}")
        self.solution, self.verdict = self.dir / "s.lean", self.dir / "v.json"
        self.solution.write_text(PROOF)

    def check(self, *args, accepted=True, status=None):
        with mock.patch.object(lean, "vet", return_value=report()), mock.patch.object(lean, "compare", return_value={
                "accepted": accepted, "sandboxed": True, "kernels": ["Lean"], "reasons": []}):
            return self.ok("check", self.path, self.solution, *args, status=(0 if accepted else 1) if status is None else status)

    def test_a_signed_verdict(self):
        for accepted, status in ((True, 0), (False, 1)):
            self.check("--verdict", self.verdict, "--sign", self.dir / "judge", accepted=accepted)
            text = self.ok("verify", self.verdict, "--signers", self.signers, status=status)
            self.assertIn("signed by judge@example.com", text)
        data = json.loads(self.verdict.read_text())
        self.assertEqual(data["terms"], bounty.terms(bounty.load(self.path)))
        self.assertEqual(data["solution_sha256"], hashlib.sha256(PROOF.encode()).hexdigest())
        self.assertEqual(data["judged"], "2030-01-01T12:00:00Z")
        self.ok("verify", self.verdict, "--signers", self.signers, "--terms", data["terms"], "--solution", self.solution, status=1)
        self.refused("other terms", "verify", self.verdict, "--signers", self.signers, "--terms", "sha256:0")
        self.refused("another solution", "verify", self.verdict, "--signers", self.signers, "--solution", self.path)
        self.refused("nobody", "verify", self.verdict, "--signers", self.others)
        for change in ({"accepted": True}, {"terms": "x"}, {"extra": 1}, {"signature": "x"}, {"signature": 5}):
            self.verdict.write_text(json.dumps({**data, **change}))
            self.assertNotIn("bug", self.ok("verify", self.verdict, "--signers", self.signers, status=2))

    def test_a_review_is_not_a_verdict(self):
        self.check("--verdict", self.verdict, "--sign", self.dir / "judge")
        data = json.loads(self.verdict.read_text())
        del data["signature"]
        from bountygate import signing
        data["signature"] = signing.sign(bounty.canonical_json(data), self.dir / "judge")
        self.verdict.write_text(json.dumps(data))
        self.refused("nobody", "verify", self.verdict, "--signers", self.signers)

    def test_only_a_full_check_is_signed(self):
        for skip in ("--even-if-not-ready", "--trust-lock", "--inadvisably-no-sandbox"):
            self.assertIn("full check", self.check("--sign", self.dir / "judge", skip, status=2))
            self.check("--verdict", self.verdict, skip)
            self.assertTrue(json.loads(self.verdict.read_text())["trial"])
        self.assertIn("no key", self.check("--sign", self.dir / "nothing", status=2))

    def test_the_verdict_of_a_reveal_names_the_solver(self):
        self.seal("Ada")
        self.reveal("Ada", True, None, "--verdict", self.verdict, "--sign", self.dir / "judge")
        self.assertIn("handed in by Ada", self.ok("verify", self.verdict, "--signers", self.signers))
        self.assertEqual(json.loads(self.verdict.read_text())["received"], "2030-01-01T12:00:00Z")


if __name__ == "__main__":
    unittest.main()
