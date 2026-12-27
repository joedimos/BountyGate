"""Command line: vet, lock, review, status, check."""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import math
import sys
import traceback
from pathlib import Path

from . import __version__, lean, signing
from .bounty import (SCHEMA, content_problems, count, is_hard_blocker, is_signed, load, problems, save, signed_text,
                     terms)

MARK = {"blocker": "✗", "warning": "!", "info": "·"}


def printable(text: str) -> str:
    """Compiler output can quote a submission, which must not be able to redraw the terminal."""
    return "".join(c if c.isprintable() or c in "\n\t" else "\N{REPLACEMENT CHARACTER}" for c in text)


def warn_if_open(r: dict):
    if not r["sandboxed"]:
        print("warning: bubblewrap is missing or cannot start, so the code in this file ran without a sandbox",
              file=sys.stderr)


def show_axioms(bounty: dict):
    extra = [x for x in bounty["permitted_axioms"] if x not in lean.STANDARD_AXIOMS]
    if extra:
        print("  ! proofs may assume these non-standard axioms: " + ", ".join(extra))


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


def parse_accept(items) -> dict:
    out = {}
    for item in items or []:
        code, sep, reason = item.partition("=")
        if not sep or not reason.strip():
            raise lean.LeanError(f"--accept needs a reason, as in --accept {code.strip()}=\"why it is fine\"")
        out[code.strip()] = reason.strip()
    return out


def cmd_vet(a) -> int:
    r = lean.vet(Path(a.file).read_text(encoding="utf-8"), a.theorem, a.project, a.budget, a.timeout)
    warn_if_open(r)
    if a.json:
        print(json.dumps(r, indent=2, ensure_ascii=False))
    else:
        show_report(r)
    return 1 if any(f["severity"] == "blocker" for f in r["findings"]) else 0


def cmd_lock(a) -> int:
    if Path(a.output).exists() and not a.force:
        raise lean.LeanError(f"{a.output} already exists. Replacing it would discard its reviews; use --force to do that")
    accepted = parse_accept(a.accept)
    axioms = lean.check_axioms(a.axiom or lean.STANDARD_AXIOMS)
    source = Path(a.file).read_text(encoding="utf-8")
    r = lean.vet(source, a.theorem, a.project, a.budget, a.timeout, dependencies_only=True)
    warn_if_open(r)
    lean.check_packages(r["environment"]["packages"])
    lean.check_judge(r["environment"]["lean"])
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
        "permitted_axioms": axioms,
        "definitions": r["definitions"],
        "vet": {"tool": f"bountygate {__version__}", "budget": a.budget, "sandboxed": r["sandboxed"],
                "hypotheses": r["hypotheses"], "findings": r["findings"]},
        "accepted": accepted,
        "reviews_required": a.reviews,
        "reviews": [],
    }
    open_items = content_problems(bounty)
    if open_items:
        show_report(r)
        print("\nNot locked:")
        for p in open_items:
            print(f"  - {p}")
        return 1
    save(a.output, bounty)
    print(f"Locked {bounty['id']} in {a.output}. It needs {count(a.reviews, 'approving review')} before it goes live.")
    print(f"  terms {terms(bounty)}")
    show_axioms(bounty)
    return 0


def cmd_review(a) -> int:
    b = load(a.bounty)
    if len(a.reads_as.split()) < 5:
        raise lean.LeanError("--reads-as should restate the Lean statement in your own words")
    if not a.by.strip():
        raise lean.LeanError("--by should name the reviewer")
    review = {
        "by": a.by, "date": dt.date.today().isoformat(), "fingerprint": b["fingerprint"], "terms": terms(b),
        "verdict": "reject" if a.reject else "approve", "reads_as": a.reads_as,
    }
    if a.sign:
        review["signature"] = signing.sign(signed_text(review), a.sign)
    b["reviews"].append(review)
    save(a.bounty, b)
    return cmd_status(a)


def cmd_status(a) -> int:
    b = load(a.bounty)
    todo = problems(b, a.signers)
    if getattr(a, "json", False):
        print(json.dumps({"bounty": b["id"], "theorem": b["theorem"], "fingerprint": b["fingerprint"], "terms": terms(b),
                          "ready": not todo, "problems": todo, "reviews_signed": bool(a.signers)}, indent=2, ensure_ascii=False))
        return 1 if todo else 0
    print(f"{b['id']}  {b.get('title') or b['theorem']}")
    print(f"  terms {terms(b)}")
    show_axioms(b)
    for code, reason in b["accepted"].items():
        print(printable(f"  ! accepted {code}: \"{reason}\""))
    for r in b["reviews"]:
        signed = "" if not a.signers else " (signed)" if is_signed(r, a.signers) else " (NOT SIGNED)"
        print(printable(f"  {r['verdict']} by {r['by']}{signed}: \"{r['reads_as']}\""))
    for p in todo:
        print(f"  - {p}")
    print("NOT READY" if todo else "READY to publish")
    return 1 if todo else 0


def cmd_check(a) -> int:
    b = load(a.bounty)
    if a.terms and a.terms != terms(b):
        raise lean.LeanError(f"these are not the terms that were published: the file has {terms(b)}")
    todo = problems(b, a.signers)
    if todo and not a.even_if_not_ready:
        raise lean.LeanError("this bounty is not ready, so nothing can be paid on it: " + "; ".join(todo))
    packages = b["environment"]["packages"]
    if packages and not a.project:
        raise lean.LeanError("this bounty has dependencies: pass --project with a built copy of them")
    if not a.trust_lock:
        now = lean.vet(b["source"], b["theorem"], a.project, b["vet"].get("budget", 20000), a.timeout,
                       version=b["environment"]["lean"], dependencies_only=True)
        if now["fingerprint"] != b["fingerprint"]:
            raise lean.LeanError("the locked source no longer matches its fingerprint, so the file was edited")
        # The findings in the file are only what the file says. Look again before money depends on them.
        # Code that nobody has accepted can also forge what this second look says.
        found = [f"{f['code']}: {f['message']}" for f in now["findings"]
                 if is_hard_blocker(f) or (f["code"] == "runs-code" and "runs-code" not in b["accepted"])]
        if found and not a.even_if_not_ready:
            raise lean.LeanError("this bounty does not pass vetting, so nothing can be paid on it: " + "; ".join(found))
    solution = Path(a.solution).read_text(encoding="utf-8")
    r = lean.compare(b, solution, a.project, a.paranoid, a.inadvisably_no_sandbox, a.timeout)
    r["bounty"], r["fingerprint"], r["terms"] = b["id"], b["fingerprint"], terms(b)
    r["reviews_signed"] = bool(a.signers)
    r["solution_sha256"] = hashlib.sha256(solution.encode()).hexdigest()
    if a.json:
        print(json.dumps(r, indent=2, ensure_ascii=False))
    else:
        print(("ACCEPTED" if r["accepted"] else "REJECTED") + f"  {b['id']}  {b['theorem']}")
        for x in r["reasons"]:
            print(f"  ✗ {x['message']}")
            for line in printable(x["detail"]).splitlines()[:8]:
                print(f"      {line}")
        show_axioms(b)
        if r["accepted"]:
            print(f"  checked by: {', '.join(r['kernels'])}")
        if not r["sandboxed"]:
            print("  ! ran without a sandbox, so do not rely on this for a payout")
    return 0 if r["accepted"] else 1


def positive(text: str) -> int:
    if int(text) < 1:
        raise argparse.ArgumentTypeError("should be at least 1")
    return int(text)


def not_negative(text: str) -> int:
    if int(text) < 0:
        raise argparse.ArgumentTypeError("cannot be negative")
    return int(text)


def amount(text: str):
    n = float(text)
    if not math.isfinite(n) or n < 0:
        raise argparse.ArgumentTypeError("should be a number that is not negative")
    return int(n) if n == int(n) else n


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="bountygate", description=__doc__)
    p.add_argument("--version", action="version", version=__version__)
    sub = p.add_subparsers(dest="command", required=True)

    def lean_options(q):
        q.add_argument("--project", help="Lake project whose Lean version and dependencies to use")
        q.add_argument("--timeout", type=positive, default=3600, help="seconds before giving up")

    def signed_only(q):
        q.add_argument("--signers", metavar="FILE", help="only count approvals signed by these people (allowed_signers format)")

    for name, fn, text in (("vet", cmd_vet, "look for problems in a statement"),
                           ("lock", cmd_lock, "vet a statement and freeze it as a bounty file")):
        q = sub.add_parser(name, help=text)
        q.add_argument("file")
        q.add_argument("theorem", nargs="?")
        q.add_argument("--budget", type=positive, default=20000, help="heartbeats (thousands) per tactic")
        lean_options(q)
        q.set_defaults(fn=fn)
        if name == "vet":
            q.add_argument("--json", action="store_true")
        else:
            q.add_argument("-o", "--output", default="bounty.json")
            q.add_argument("--title", default="")
            q.add_argument("--reward", type=amount)
            q.add_argument("--currency", default="USD")
            q.add_argument("--reviews", type=not_negative, default=2, help="approving reviews needed (default 2)")
            q.add_argument("--accept", action="append", metavar="CODE=REASON")
            q.add_argument("--axiom", action="append", help="allowed axiom, instead of the standard three (repeat)")
            q.add_argument("--force", action="store_true", help="replace an existing bounty file and its reviews")

    q = sub.add_parser("review", help="record what the statement says, in a person's own words")
    q.add_argument("bounty")
    q.add_argument("--by", required=True)
    q.add_argument("--reads-as", required=True)
    g = q.add_mutually_exclusive_group(required=True)
    g.add_argument("--approve", action="store_true")
    g.add_argument("--reject", action="store_true")
    q.add_argument("--sign", metavar="KEY", help="sign the review with this SSH key")
    signed_only(q)
    q.set_defaults(fn=cmd_review)

    q = sub.add_parser("status", help="say whether a bounty is ready to publish")
    q.add_argument("bounty")
    q.add_argument("--json", action="store_true")
    signed_only(q)
    q.set_defaults(fn=cmd_status)

    q = sub.add_parser("check", help="judge a submitted proof with `lake comparator`")
    q.add_argument("bounty")
    q.add_argument("solution")
    lean_options(q)
    q.add_argument("--terms", metavar="HASH", help="refuse unless these are the bounty's terms")
    signed_only(q)
    q.add_argument("--json", action="store_true")
    q.add_argument("--paranoid", action="store_true", help="also run the independent kernels bundled with Lean")
    q.add_argument("--even-if-not-ready", action="store_true")
    q.add_argument("--trust-lock", action="store_true", help="skip vetting the locked statement again")
    q.add_argument("--inadvisably-no-sandbox", action="store_true")
    q.set_defaults(fn=cmd_check)
    return p


def main(argv=None) -> int:
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(errors="backslashreplace")
    a = build_parser().parse_args(argv)
    try:
        return a.fn(a)
    except (lean.LeanError, OSError, json.JSONDecodeError, UnicodeDecodeError) as e:
        print(f"error: {printable(str(e))}", file=sys.stderr)
    except Exception:
        # Python would exit with 1 here, and 1 means "rejected".
        traceback.print_exc()
        print("error: this is a bug in bountygate, not a verdict", file=sys.stderr)
    return 2
