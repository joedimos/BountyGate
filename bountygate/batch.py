"""Vet many files at once, and present the results to people, programs and GitHub."""

from __future__ import annotations

import json
import os
import re
import secrets
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from . import __version__, lean, limits
from .bounty import count

SCHEMA = "bountygate-batch/1"
MARK = {"clean": "✓", "warnings": "!", "blocked": "✗", "error": "?"}
SAID = {"clean": "clean", "warnings": "need answers", "blocked": "blocked", "error": "could not be vetted"}
MARKER = "<!-- bountygate -->"


def collect(paths) -> list[Path]:
    """The Lean files in `paths`, without a project's configuration, its dependencies or anything hidden."""
    out = []
    for path in map(Path, paths):
        if not path.is_dir():
            out.append(path)
            continue
        for folder, inside, files in os.walk(path):
            inside[:] = sorted(d for d in inside if not d.startswith("."))
            out += [Path(folder, f) for f in sorted(files) if f.endswith(".lean") and f != "lakefile.lean" and not f.startswith(".")]
    if not out:
        raise lean.LeanError("found no .lean files in " + ", ".join(map(str, paths)))
    return list(dict.fromkeys(out))


def default_jobs() -> int:
    """Lean uses several cores for each file, and Mathlib takes about 2 GB."""
    memory = limits.machine_memory()
    return max(1, min((os.cpu_count() or 2) // 2, memory // (4 * limits.GB) if memory else 1))


def verdict(report: dict) -> str:
    if "error" in report:
        return "error"
    found = {f["severity"] for f in report["findings"]}
    return "blocked" if "blocker" in found else "warnings" if "warning" in found else "clean"


def vet_files(files, project=None, budget=lean.BUDGET, timeout=3600, memory=None, jobs=None, proved=False,
              progress=lambda results: None) -> dict:
    """Vet every theorem in every file whose proof is `sorry`, and with `proved` the others too. `progress` is called with the results of each file, in order."""
    toolchain = lean.Toolchain(project)
    toolchain.engine()

    def one(file):
        try:
            source = Path(file).read_text(encoding="utf-8-sig")
            found = lean.vet_all(source, toolchain, budget, timeout, memory, proved)
        except (lean.LeanError, OSError, UnicodeDecodeError) as e:
            found = [{"theorem": "", "error": str(e)}]
        return [{"file": str(file), "verdict": verdict(r), **r} for r in found]

    results: list[dict] = []
    seen: dict[str, str] = {}
    with ThreadPoolExecutor(jobs or default_jobs()) as pool:
        for found in pool.map(one, files):
            for r in found:
                if "fingerprint" in r:
                    r["same_as"] = seen.get(r["fingerprint"])
                    seen.setdefault(r["fingerprint"], place(r))
            results += found
            progress(found)
    tally = {v: sum(r["verdict"] == v for r in results) for v in MARK}
    return {"schema": SCHEMA, "tool": f"bountygate {__version__}", "lean": toolchain.number,
            "summary": {"files": len(files), "files_with_nothing_to_prove": len(files) - len({r["file"] for r in results}),
                        "statements": sum(bool(r["theorem"]) for r in results), **tally}, "results": results}


def place(r: dict) -> str:
    return r["file"] + (f":{r['line']}" if r.get("line") else "")


def codes(r: dict) -> list[str]:
    """What was found, worst first, without the notes."""
    order = ["blocker", "warning"]
    found = sorted((f for f in r.get("findings", []) if f["severity"] in order), key=lambda f: order.index(f["severity"]))
    return list(dict.fromkeys(f["code"] for f in found))


def summary_line(batch: dict) -> str:
    s = batch["summary"]
    parts = [f"{s[v]} {SAID[v]}" for v in MARK if s[v]]
    empty = s["files_with_nothing_to_prove"]
    if empty:
        parts.append(f"{count(empty, 'file')} with nothing to prove")
    return f"{count(s['statements'], 'statement')} in {count(s['files'], 'file')}: " + ", ".join(parts)


def exit_code(batch: dict, fail_on: str) -> int:
    """2 when something could not be vetted, because then nobody knows whether it is fine."""
    s = batch["summary"]
    if fail_on == "never":
        return 0
    if s["error"]:
        return 2
    return 1 if s["blocked"] or (fail_on == "warning" and s["warnings"]) else 0


# What follows quotes files that anybody may have written, in places where some characters have a meaning.

def code_span(text: str, limit=300) -> str:
    """Text as Markdown code, where links, mentions and HTML do nothing."""
    text = " ".join("".join(c if c.isprintable() else " " for c in text).split())
    text = text[:limit] + "…" if len(text) > limit else text
    fence = "`" * (1 + max((len(run) for run in re.findall("`+", text)), default=0))
    pad = " " if text.startswith("`") or text.endswith("`") else ""
    # Inside a table, GitHub needs `\|` even in code.
    return f"{fence}{pad}{text}{pad}{fence}".replace("|", "\\|") if text else ""


def markdown(batch: dict, limit=60_000) -> str:
    """A report for a pull request or a job summary. GitHub refuses comments over 65,536 characters."""
    out = [MARKER, "### BountyGate", "", summary_line(batch), ""]
    rows = sorted(batch["results"], key=lambda r: ["blocked", "error", "warnings", "clean"].index(r["verdict"]))
    shown = [r for r in rows if r["verdict"] != "clean"]
    if shown:
        out += ["| | Theorem | Findings |", "| --- | --- | --- |"]
    size, left = sum(map(len, out)) + len(out), len(shown)
    for r in shown:
        if r["verdict"] == "error":
            cell = "could not be vetted: " + code_span(r["error"])
        else:
            parts = []
            for f in r["findings"]:
                if f["severity"] != "info":
                    detail = f"<br>{code_span(f['detail'])}" if f.get("detail") else ""
                    parts.append(f"{MARK['blocked' if f['severity'] == 'blocker' else 'warnings']} **{f['code']}**: {code_span(f['message'])}{detail}")
            cell = "<br>".join(parts)
        name = f"{code_span(r['theorem'])}<br>" if r["theorem"] else ""
        line = f"| {MARK[r['verdict']]} | {name}{code_span(place(r))} | {cell} |"
        if size + len(line) + 200 > limit:
            break
        out.append(line)
        size += len(line) + 1
        left -= 1
    if left:
        out += ["", f"… and {left} more. The job's log has all of them."]
    copies = [r for r in batch["results"] if r.get("same_as")][:20]
    if copies and not left:
        out += ["", "Same statement more than once:", ""]
        out += [f"- {code_span(place(r))} and {code_span(r['same_as'])}" for r in copies]
    if batch["summary"]["clean"]:
        out += ["", "Clean means that automation found no problem. People still need to confirm the meaning."]
    return "\n".join(out) + "\n"


def _escape(text: str, extra="") -> str:
    for c in "%\r\n" + extra:
        text = text.replace(c, f"%{ord(c):02X}")
    return text


def github_commands(batch: dict) -> list[str]:
    """Commands that make GitHub show each finding next to its line."""
    out = []
    for r in batch["results"]:
        found = [{"severity": "blocker", "code": "not vetted", "message": r["error"], "detail": ""}] if r["verdict"] == "error" \
            else [f for f in r["findings"] if f["severity"] != "info"]
        for f in found:
            kind = "error" if f["severity"] == "blocker" else "warning"
            where = f"file={_escape(r['file'], ',:')}" + (f",line={r['line']}" if r.get("line") else "")
            text = f["message"] + (f"\n{f['detail']}" if f.get("detail") else "")
            out.append(f"::{kind} {where},title={_escape(f['code'], ',:')}::{_escape(text[:2000])}")
    return out


class quoted:
    """While this is active, GitHub does not read commands in what we print, whatever the files contain."""

    def __enter__(self):
        self.token = secrets.token_hex(16)
        print(f"::stop-commands::{self.token}", flush=True)

    def __exit__(self, *_):
        print(f"::{self.token}::", flush=True)


def to_json(batch: dict) -> str:
    return json.dumps(batch, indent=2, ensure_ascii=False)
