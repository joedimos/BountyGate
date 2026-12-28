"""How well `vet` tells good statements from bad ones, on the statements in tests/corpus.

Each one says which findings it should get. If `vet` gets a statement of yours wrong, add it there.
"""

import os
import re
import sys
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE)]

from bountygate import lean  # noqa: E402
from test_bountygate import MATHLIB, vet, worrying  # noqa: E402


def corpus(name):
    """The cases in a file of tests/corpus, as (name, source, codes that must appear, codes that may)."""
    head, *cases = re.split(r"^--! ", (HERE / "corpus" / f"{name}.lean").read_text(), flags=re.M)
    imports = "".join(re.findall(r"^import .*\n", head, flags=re.M))
    for case in cases:
        title, _, source = case.partition("\n")
        label, must, may = title.split("|")
        yield label.strip(), imports + source, set(must.split()), set(may.split())


class Corpus(unittest.TestCase):
    """How well vetting tells good statements from bad ones. A change to the engine should not make this worse."""

    def judge(self, name, project=None):
        def one(case):
            try:
                return worrying(vet(source=case[1], project=project))
            except lean.LeanError as e:
                return {"ERROR", str(e)} if "ERROR" not in case[2] else {"ERROR"}
        lean.Toolchain(project).engine()
        cases = list(corpus(name))
        with ThreadPoolExecutor(min(4, os.cpu_count() or 1)) as pool:
            for (label, source, must, may), found in zip(cases, pool.map(one, cases)):
                with self.subTest(label):
                    self.assertEqual((must - found, found - must - may), (set(), set()), "(missed, unexpected)")

    def test_broken_statements(self):
        self.judge("broken")

    def test_statements_that_are_fine(self):
        self.judge("honest")

    @unittest.skipUnless(MATHLIB, "set BOUNTYGATE_MATHLIB to a project with Mathlib")
    def test_mathlib(self):
        self.judge("mathlib", MATHLIB)


if __name__ == "__main__":
    unittest.main()
