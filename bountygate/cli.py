"""Command line: vet, lock, review, status, check."""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import sys
from pathlib import Path

from . import __version__, lean

SCHEMA = "bountygate/1"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
# A bounty for an easy theorem can be a deliberate choice. A false or vacuous one cannot.
ACCEPTABLE_BLOCKERS = {"trivial", "known"}
MARK = {"blocker": "✗", "warning": "!", "info": "·"}


def count(n: int, thing: str) -> str:
    return f"{n} {thing}" + ("" if n == 1 else "s")


def show_report(r: dict):
    print(f"{r['theorem']} : {r['statement']}")
    if r["findings"] or r["hypotheses"]["status"] == "satisfiable":
        print()
    order = {"blocker": 0, "warning": 1, "info": 2}
    for f in sorted(r["findings"], key=lambda f: order[f["severity"]]):
        print(f"  {MARK[f['severity']]} {f['code']}: {f['message']}")
        if f["detail"]:
            print(f"      {f['detail']}")
    h = r["hypotheses"]
    if h["status"] == "satisfiable":
        print(f"  ✓ the hypotheses can hold: {h['detail']}")
    if any(f["code"] == "custom-notation" for f in r["findings"]):
        print(f"\n  raw form: {r['statement_raw']}")
    if r["definitions"]:
        print("\n  Definitions to review: " + ", ".join(d["name"] for d in r["definitions"]))
    n = sum(f["severity"] == "blocker" for f in r["findings"])
    w = len({f["code"] for f in r["findings"] if f["severity"] == "warning"})
    if n:
        print(f"\nBLOCKED: {count(n, 'problem')} to fix")
    elif w:
        print(f"\nNEEDS ANSWERS: {count(w, 'warning')} to fix or accept with a reason")
    else:
        print("\nCLEAN: no problems found by automation. People still need to confirm the meaning.")


def problems(bounty: dict) -> list[str]:
    """Why this bounty is not ready to publish. An empty list means it is."""
    out = []
    accepted = bounty["accepted"]
    for f in bounty["vet"]["findings"]:
        if f["severity"] == "blocker" and not (f["code"] in ACCEPTABLE_BLOCKERS and f["code"] in accepted):
            out.append(f"{f['code']}: {f['message']}")
        if f["severity"] == "warning" and f["code"] not in accepted:
            line = f"{f['code']} has no answer"
            if line not in out:
                out.append(line)
    if hashlib.sha256(bounty["source"].encode()).hexdigest() != bounty["source_sha256"]:
        out.append("the Lean source was changed after locking")
    latest = {}
    for r in bounty["reviews"]:
        if r["fingerprint"] == bounty["fingerprint"]:
            latest[r["by"].strip().casefold()] = r
    rejected = [r["by"] for r in latest.values() if r["verdict"] == "reject"]
    approved = [r for r in latest.values() if r["verdict"] == "approve"]
    if rejected:
        out.append("rejected by " + ", ".join(rejected))
    missing = bounty["reviews_required"] - len(approved)
    if missing > 0:
        out.append(f"needs {count(missing, 'more approving review')}")
    return out


def load(path: str) -> dict:
    data = json.loads(Path(path).read_text())
    if data.get("schema") != SCHEMA:
        raise lean.LeanError(f"{path} is not a {SCHEMA} file")
    return data


def save(path: str, data: dict):
    Path(path).write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")


def parse_accept(items) -> dict:
    out = {}
    for item in items or []:
        code, sep, reason = item.partition("=")
        if not sep or not reason.strip():
            raise lean.LeanError(f"--accept needs a reason, as in --accept {code.strip()}=\"why it is fine\"")
        out[code.strip()] = reason.strip()
    return out


def cmd_vet(a) -> int:
    r = lean.vet(Path(a.file).read_text(), a.theorem, a.project, a.budget, a.timeout)
    if a.json:
        print(json.dumps(r, indent=2, ensure_ascii=False))
    else:
        show_report(r)
    return 1 if any(f["severity"] == "blocker" for f in r["findings"]) else 0


def cmd_lock(a) -> int:
    source = Path(a.file).read_text()
    r = lean.vet(source, a.theorem, a.project, a.budget, a.timeout)
    accepted = parse_accept(a.accept)
    unknown = set(accepted) - {f["code"] for f in r["findings"]}
    if unknown:
        raise lean.LeanError("--accept names findings that were not reported: " + ", ".join(sorted(unknown)))
    bounty = {
        "schema": SCHEMA,
        "id": "bg-" + r["fingerprint"].split(":")[1][:12],
        "title": a.title,
        "created": dt.date.today().isoformat(),
        "reward": {"amount": a.reward, "currency": a.currency} if a.reward is not None else None,
        "theorem": r["theorem"],
        "statement": r["statement"],
        "statement_raw": r["statement_raw"],
        "fingerprint": r["fingerprint"],
        "source": source,
        "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
        "environment": r["environment"],
        "permitted_axioms": a.axiom or AXIOMS,
        "definitions": r["definitions"],
        "vet": {"tool": f"bountygate {__version__}", "hypotheses": r["hypotheses"], "findings": r["findings"]},
        "accepted": accepted,
        "reviews_required": a.reviews,
        "reviews": [],
    }
    open_items = [p for p in problems(bounty) if not p.startswith("needs ")]
    if open_items:
        show_report(r)
        print("\nNot locked:")
        for p in open_items:
            print(f"  - {p}")
        return 1
    save(a.output, bounty)
    print(f"Locked {bounty['id']} in {a.output}. It needs {count(a.reviews, 'approving review')} before it goes live.")
    return 0


def cmd_review(a) -> int:
    b = load(a.bounty)
    if len(a.reads_as.split()) < 5:
        raise lean.LeanError("--reads-as should restate the Lean statement in your own words")
    b["reviews"].append({
        "by": a.by, "date": dt.date.today().isoformat(), "fingerprint": b["fingerprint"],
        "verdict": "reject" if a.reject else "approve", "reads_as": a.reads_as,
    })
    save(a.bounty, b)
    return cmd_status(a)


def cmd_status(a) -> int:
    b = load(a.bounty)
    print(f"{b['id']}  {b['title'] or b['theorem']}")
    for r in b["reviews"]:
        print(f"  {r['verdict']} by {r['by']}: \"{r['reads_as']}\"")
    todo = problems(b)
    for p in todo:
        print(f"  - {p}")
    print("NOT READY" if todo else "READY to publish")
    return 1 if todo else 0


def cmd_check(a) -> int:
    b = load(a.bounty)
    todo = problems(b)
    if todo and not a.even_if_not_ready:
        raise lean.LeanError("this bounty is not ready, so nothing can be paid on it: " + "; ".join(todo))
    if not a.trust_lock:
        now = lean.vet(b["source"], b["theorem"], a.project, budget=1)
        if now["fingerprint"] != b["fingerprint"]:
            raise lean.LeanError("the locked source no longer matches its fingerprint: wrong Lean version, or an edited file")
    solution = Path(a.solution).read_text()
    r = lean.compare(b, solution, a.project, a.paranoid, a.inadvisably_no_sandbox, a.timeout)
    r["bounty"], r["fingerprint"] = b["id"], b["fingerprint"]
    r["solution_sha256"] = hashlib.sha256(solution.encode()).hexdigest()
    if a.json:
        print(json.dumps(r, indent=2, ensure_ascii=False))
    else:
        print(("ACCEPTED" if r["accepted"] else "REJECTED") + f"  {b['id']}  {b['theorem']}")
        for x in r["reasons"]:
            print(f"  ✗ {x['message']}")
            for line in x["detail"].splitlines()[:8]:
                print(f"      {line}")
        if r["accepted"]:
            print(f"  checked by: {', '.join(r['kernels'])}")
        if not r["sandboxed"]:
            print("  ! ran without a sandbox, so do not rely on this for a payout")
    return 0 if r["accepted"] else 1


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="bountygate", description=__doc__)
    p.add_argument("--version", action="version", version=__version__)
    sub = p.add_subparsers(dest="command", required=True)

    def lean_options(q):
        q.add_argument("--project", help="Lake project whose Lean version and dependencies to use")
        q.add_argument("--timeout", type=int, default=3600, help="seconds before giving up")

    for name, fn, text in (("vet", cmd_vet, "look for problems in a statement"),
                           ("lock", cmd_lock, "vet a statement and freeze it as a bounty file")):
        q = sub.add_parser(name, help=text)
        q.add_argument("file")
        q.add_argument("theorem", nargs="?")
        q.add_argument("--budget", type=int, default=20000, help="heartbeats (thousands) per tactic")
        lean_options(q)
        q.set_defaults(fn=fn)
        if name == "vet":
            q.add_argument("--json", action="store_true")
        else:
            q.add_argument("-o", "--output", default="bounty.json")
            q.add_argument("--title", default="")
            q.add_argument("--reward", type=float)
            q.add_argument("--currency", default="USD")
            q.add_argument("--reviews", type=int, default=2, help="approving reviews needed (default 2)")
            q.add_argument("--accept", action="append", metavar="CODE=REASON")
            q.add_argument("--axiom", action="append", help="allowed axiom (repeat; default: the standard three)")

    q = sub.add_parser("review", help="record what the statement says, in a person's own words")
    q.add_argument("bounty")
    q.add_argument("--by", required=True)
    q.add_argument("--reads-as", required=True)
    g = q.add_mutually_exclusive_group(required=True)
    g.add_argument("--approve", action="store_true")
    g.add_argument("--reject", action="store_true")
    q.set_defaults(fn=cmd_review)

    q = sub.add_parser("status", help="say whether a bounty is ready to publish")
    q.add_argument("bounty")
    q.set_defaults(fn=cmd_status)

    q = sub.add_parser("check", help="judge a submitted proof with `lake comparator`")
    q.add_argument("bounty")
    q.add_argument("solution")
    lean_options(q)
    q.add_argument("--json", action="store_true")
    q.add_argument("--paranoid", action="store_true", help="also run the independent kernels bundled with Lean")
    q.add_argument("--even-if-not-ready", action="store_true")
    q.add_argument("--trust-lock", action="store_true", help="skip recomputing the fingerprint")
    q.add_argument("--inadvisably-no-sandbox", action="store_true")
    q.set_defaults(fn=cmd_check)
    return p


def main(argv=None) -> int:
    a = build_parser().parse_args(argv)
    try:
        return a.fn(a)
    except (lean.LeanError, OSError, json.JSONDecodeError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
