"""The steps of the GitHub Action in action.yml that are easier to get right, and to test, in Python."""

from __future__ import annotations

import json
import os
import sys
from pathlib import Path

from . import batch, cli
from .lean import LeanError


def find(listing: str, paths: list[str]):
    """Write the files to vet to `listing`, separated by NUL, which no name can contain."""
    try:
        files = batch.collect(paths)
    except LeanError:
        files = []
    changed = Path(listing + ".changed")
    if changed.exists():
        wanted = {os.path.normpath(line) for line in changed.read_text(encoding="utf-8").splitlines()}
        files = [f for f in files if os.path.normpath(f) in wanted]
    Path(listing).write_bytes(b"\0".join(os.fsencode(f) for f in files))
    print(f"{len(files)} Lean file(s) to vet")


def output(name: str, value):
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as f:
        f.write(f"{name}={value}\n")


def vet(listing: str, arguments: list[str]) -> int:
    files = [os.fsdecode(f) for f in Path(listing).read_bytes().split(b"\0") if f]
    if not files:
        print("There are no Lean files to vet.")
        output("blocked", 0)
        return 0
    folder = Path(os.environ["RUNNER_TEMP"])
    report, markdown = folder / "bountygate.json", folder / "bountygate.md"
    for old in (report, markdown):
        old.unlink(missing_ok=True)
    status = cli.main(["batch", *arguments, "--json", str(report), "--markdown", str(markdown), "--", *files])
    if markdown.exists():
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as f:
            f.write(markdown.read_text(encoding="utf-8"))
        output("json", report)
        output("markdown", markdown)
        output("blocked", json.loads(report.read_text(encoding="utf-8"))["summary"]["blocked"])
    return status


if __name__ == "__main__":
    step, listing, *rest = sys.argv[1:]
    sys.exit(find(listing, rest) if step == "find" else vet(listing, rest))
