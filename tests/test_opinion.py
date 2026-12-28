"""The second opinion. A server on this machine stands in for the API, so nothing is sent anywhere."""

import contextlib
import http.server
import io
import json
import os
import sys
import tempfile
import threading
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE)]

from bountygate import cli, opinion

try:
    import anthropic
except ImportError:
    anthropic = None

SOURCE = '''/-- The product of two primes, says the author -/
def P (n : Nat) : Prop := ∃ k, n = 2 * k  -- even!
/- a /- nested -/ remark -/
theorem Big.secret_name (n : Nat) (h : P n) : P (n * n) := by sorry
theorem Big.secret_name.example1 : P 4 := by sorry
'''


class Text(unittest.TestCase):
    def test_comments_go_and_code_stays(self):
        for source, code in {
            "a -- b\nc": "a\nc\n", "a /- b /- c -/ d -/ e": "a   e\n", "/-! x -/\ndef y := 1": "def y := 1\n",
            '"-- /- " ++ x -- y': '"-- /- " ++ x\n', 'r#"a "-- b"# -- c': 'r#"a "-- b"#\n', "'\"' -- \"": "'\"'\n",
            "x' -- y'": "x'\n", "«a--b» -- c": "«a--b»\n", r'"\"--" -- a': r'"\"--"' + "\n", "/- never closed": "\n",
            "f 'a' '\\'' -- x": "f 'a' '\\''\n",
        }.items():
            with self.subTest(source):
                self.assertEqual(opinion.without_comments(source).split(), code.split())

    def test_the_model_does_not_see_what_was_meant(self):
        text = opinion.blind(SOURCE, "Big.secret_name")
        for word in ("primes", "even", "remark", "secret"):
            self.assertNotIn(word, text)
        self.assertIn("theorem main_theorem (n : Nat) (h : P n) : P (n * n)", text)
        inside = opinion.blind("namespace A\ntheorem add (x : Nat) : Nat.add x x = x := by sorry", "A.add")
        self.assertIn("theorem main_theorem (x : Nat) : Nat.add x x = x", inside)


class Server(http.server.BaseHTTPRequestHandler):
    answers: list = []
    seen: list = []

    def log_message(self, *_):
        pass

    def reply(self, status, body):
        data = json.dumps(body).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self):
        self.reply(200, {"data": [{"type": "model", "id": "model-a", "display_name": "A", "created_at": "2026-01-01T00:00:00Z"}],
                         "has_more": False, "first_id": "model-a", "last_id": "model-a"})

    def do_POST(self):
        self.seen.append(json.loads(self.rfile.read(int(self.headers["Content-Length"]))))
        answer = self.answers.pop(0)
        if isinstance(answer, int):
            return self.reply(answer, {"type": "error", "error": {"type": "x", "message": "server says no"}})
        text, stop = answer if isinstance(answer, tuple) else (json.dumps(answer), "end_turn")
        self.reply(200, {"id": "m", "type": "message", "role": "assistant", "model": "model-a", "stop_reason": stop,
                         "stop_sequence": None, "usage": {"input_tokens": 1, "output_tokens": 1},
                         "content": [{"type": "thinking", "thinking": "", "signature": "s"}, {"type": "text", "text": text}]})


READING = {"reads_as": "The square of an even number is even.", "surprises": ["0 counts as even"]}


@unittest.skipUnless(anthropic, "needs the anthropic package")
class Opinion(unittest.TestCase):
    def setUp(self):
        Server.answers, Server.seen = [], []
        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Server)
        threading.Thread(target=server.serve_forever, daemon=True).start()
        self.addCleanup(server.server_close)
        self.addCleanup(server.shutdown)
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.file = Path(folder.name) / "p.lean"
        self.file.write_text(SOURCE, encoding="utf-8")
        env = {k: v for k, v in os.environ.items() if not k.startswith("ANTHROPIC_") and k != opinion.MODEL}
        env.update(ANTHROPIC_BASE_URL=f"http://127.0.0.1:{server.server_port}", ANTHROPIC_API_KEY="none", NO_PROXY="127.0.0.1",
                   HOME=folder.name)
        patch = mock.patch.dict(os.environ, env, clear=True)
        patch.start()
        self.addCleanup(patch.stop)

    def ask(self, answers, *args, model="model-a"):
        Server.answers = list(answers)
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
            status = cli.main(["opinion", str(self.file), *(["--model", model] if model else []), *args])
        return status, out.getvalue()

    def test_reading_alone(self):
        status, text = self.ask([READING])
        self.assertEqual(status, 0, text)
        self.assertIn("The square of an even number", text)
        self.assertIn("0 counts as even", text)
        self.assertIn("not a review", text)
        self.assertNotIn("secret", json.dumps(Server.seen))

    def test_comparison(self):
        difference = {"problem": "primes", "lean": "even numbers", "why_it_matters": "it is another claim"}
        for differences, verdict, shown, code in (([], "same", "found no difference", 0), ([difference], "different", "DIFFERS", 1),
                                                  ([], "unclear", "cannot tell", 1), ([difference], "same", "cannot tell", 1)):
            with self.subTest(verdict=verdict, n=len(differences)):
                Server.seen.clear()
                status, text = self.ask([READING, {"differences": differences, "verdict": verdict}], "--informal", "Products of primes")
                self.assertEqual(status, code, text)
                self.assertIn(shown, text)
                first, second = (json.dumps(x) for x in Server.seen)
                self.assertNotIn("Products of primes", first)
                self.assertIn("Products of primes", second)

    def test_no_answer_is_an_error(self):
        for answer in (("", "refusal"), ('{"reads_as": "cut o', "max_tokens"), ("", "schema_enforcement_failed"),
                       ("not json", "end_turn"), ("{}", "end_turn"), ("[1]", "end_turn"), 401, 400, 404):
            with self.subTest(answer):
                status, text = self.ask([answer])
                self.assertEqual(status, 2, text)
                self.assertNotIn("bug", text)

    def test_choosing_a_model(self):
        status, text = self.ask([], model=None)
        self.assertEqual(status, 2)
        self.assertIn("You can use: model-a", text)
        os.environ[opinion.MODEL] = "model-b"
        self.assertEqual(self.ask([READING], model=None)[0], 0)
        self.assertEqual(Server.seen[-1]["model"], "model-b")

    def test_no_credentials(self):
        del os.environ["ANTHROPIC_API_KEY"]
        status, text = self.ask([READING])
        self.assertEqual(status, 2, text)
        self.assertIn("ant auth login", text)


if __name__ == "__main__":
    unittest.main()
