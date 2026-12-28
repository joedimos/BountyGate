"""Vet a Lean statement before anyone is paid to prove it, and judge the proofs."""

from __future__ import annotations

import argparse
import contextlib
import datetime as dt
import hashlib
import json
import math
import os
import re
import sys
import traceback
from pathlib import Path

from . import __version__, batch, lean, limits, opinion, signing, site, submissions
from .bounty import (
    SCHEMA,
    alone,
    canonical_json,
    content_problems,
    count,
    is_hard_blocker,
    is_signed,
    load,
    person,
    printable,
    problems,
    save,
    signed_text,
    terms,
)

MARK = {"blocker": "✗", "warning": "!", "info": "·"}


def say(text="", file=None):
    """Print something that may quote other people, whose words must not pass for ours.

    Every line after the first is indented, so a line break in somebody's name cannot fake a verdict."""
    body = text.lstrip("\n")
    print(text[:len(text) - len(body)] + printable(body).replace("\n", "\n      "), file=file)


def warn_if_open(r: dict):
    if not r["sandboxed"]:
        say("warning: bubblewrap is missing or cannot start, so the code in this file ran without a sandbox",
              file=sys.stderr)


def show_axioms(bounty: dict):
    extra = [x for x in bounty["permitted_axioms"] if x not in lean.STANDARD_AXIOMS]
    if extra:
        say("  ! proofs may assume these non-standard axioms: " + ", ".join(extra))


def show_report(r: dict):
    say(f"{r['theorem']} : {r['statement']}")
    if r["findings"] or r["hypotheses"]["status"] == "satisfiable":
        say()
    order = {"blocker": 0, "warning": 1, "info": 2}
    for f in sorted(r["findings"], key=lambda f: order[f["severity"]]):
        say(f"  {MARK[f['severity']]} {f['code']}: {f['message']}")
        if f["detail"]:
            say(f"      {f['detail']}")
    h = r["hypotheses"]
    if h["status"] == "satisfiable":
        say(f"  ✓ the hypotheses can hold: {h['detail']}")
    if any(f["code"] == "custom-notation" for f in r["findings"]):
        say(f"\n  raw form: {r['statement_raw']}")
    if r["definitions"]:
        say("\n  Definitions to review: " + ", ".join(d["name"] for d in r["definitions"]))
    n = sum(f["severity"] == "blocker" for f in r["findings"])
    w = len({f["code"] for f in r["findings"] if f["severity"] == "warning"})
    if n:
        say(f"\nBLOCKED: {count(n, 'problem')} to fix")
    elif w:
        say(f"\nNEEDS ANSWERS: {count(w, 'warning')} to fix or accept with a reason")
    else:
        say("\nCLEAN: no problems found by automation. People still need to confirm the meaning.")


def parse_accept(items) -> dict:
    out = {}
    for item in items or []:
        code, sep, reason = item.partition("=")
        if not sep or not reason.strip():
            raise lean.LeanError(f"--accept needs a reason, as in --accept {code.strip()}=\"why it is fine\"")
        out[code.strip()] = reason.strip()
    return out


def text_or_file(text: str) -> str:
    """The text itself, or what is in FILE for @FILE."""
    text = (read(text[1:]) if text.startswith("@") else text).strip()
    if not text:
        raise lean.LeanError("the problem in words is empty")
    return text


def read(path) -> str:
    return Path(path).read_text(encoding="utf-8-sig")  # some editors on Windows put a mark at the start


def memory_limit(a) -> float | None:
    """In GB. Without a wish, leave the machine some room, so that Lean is stopped before other programs are."""
    if a.memory is not None:
        return a.memory or None
    machine = limits.machine_memory()
    return round(machine / limits.GB * 0.8, 1) if machine else None


def cmd_vet(a) -> int:
    r = lean.vet(read(a.file), a.theorem, a.project, a.budget, a.timeout, memory=memory_limit(a))
    warn_if_open(r)
    if a.json:
        print(json.dumps(r, indent=2, ensure_ascii=False))
    else:
        show_report(r)
    return 1 if any(f["severity"] == "blocker" for f in r["findings"]) else 0


def cmd_opinion(a) -> int:
    if a.file.endswith(".json"):
        if a.theorem:
            raise lean.LeanError("a bounty file has only one theorem, so do not name one")
        b = load(a.file)
        source, theorem, informal = b["source"], b["theorem"], b.get("informal")
    else:
        source, theorem, informal = read(a.file), a.theorem, None
        if not theorem:
            found = re.findall(r"^\s*(?:@\[[^\]]*\]\s*)?theorem\s+([^\s:({\[]+)", opinion.without_comments(source), re.M)
            found = [n for n in found if not re.search(r"\.(witness|example\w*)$", n)]
            if len(found) != 1:
                raise lean.LeanError("name the theorem to ask about" + (", one of: " + ", ".join(found) if found else ""))
            theorem = found[0]
    if a.informal:
        informal = text_or_file(a.informal)
    r = opinion.opinion(source, theorem, informal, a.model)
    if a.json:
        print(json.dumps(r, indent=2, ensure_ascii=False))
    else:
        say(f"{r['model']} read only the Lean, and says that {theorem} states:\n")
        say("  " + r["reads_as"].strip())
        for s in r["surprises"]:
            say(f"\n  ! {s}")
        for d in r["differences"]:
            say(f"\n  ✗ in words: {d['problem']}")
            say(f"    in Lean:  {d['lean']}")
            say(f"    {d['why_it_matters']}")
        say("\n" + {"same": "It found no difference from the problem in words.",
                    "different": "It thinks that this DIFFERS from the problem in words.",
                    "unclear": "It cannot tell whether this is the problem in words.",
                    None: "There is no problem in words to compare this with. Add one with --informal."}[r["verdict"]])
        say("This is a model's opinion, which can be wrong both ways. It is not a review.")
    return 1 if r["verdict"] in ("different", "unclear") else 0


def cmd_batch(a) -> int:
    def show(found):
        for r in found:
            words = r["error"] if r["verdict"] == "error" else ", ".join(batch.codes(r)) or "clean"
            say(f"{batch.MARK[r['verdict']]} {batch.place(r)}  {r['theorem']}  {words}")
            if r.get("same_as"):
                say(f"    the same statement as {r['same_as']}")

    files = batch.collect(a.paths)
    quiet = a.json == "-"
    with batch.quoted() if a.github else contextlib.nullcontext():
        result = batch.vet_files(files, a.project, a.budget, a.timeout, memory_limit(a), a.jobs, a.proved,
                                 (lambda found: None) if quiet else show)
        if quiet:
            print(batch.to_json(result))
        else:
            say("\n" + batch.summary_line(result))
        if not all(r.get("sandboxed", True) for r in result["results"]):
            warn_if_open({"sandboxed": False})
    if a.json and not quiet:
        Path(a.json).write_text(batch.to_json(result) + "\n", encoding="utf-8")
    if a.markdown:
        Path(a.markdown).write_text(batch.markdown(result), encoding="utf-8")
    if a.github:
        print("\n".join(batch.github_commands(result)))
    return batch.exit_code(result, a.fail_on)


def refuse_to_replace(a):
    if Path(a.output).exists() and not a.force:
        raise lean.LeanError(f"{a.output} already exists. Replacing it would discard its reviews; use --force to do that")


def cmd_lock(a) -> int:
    refuse_to_replace(a)
    accepted = parse_accept(a.accept)
    optional = {}
    if a.informal:
        optional["informal"] = text_or_file(a.informal)
    if a.deadline:
        end = submissions.read_time(a.deadline)
        if end < submissions.now():
            raise lean.LeanError(f"the deadline {a.deadline} has passed")
        optional["deadline"] = submissions.show_time(end)
    if a.reveal_days:
        if a.reveal_days > 365:
            raise lean.LeanError("--reveal-days can be at most 365, because a payout may have to wait that long")
        optional["reveal_days"] = a.reveal_days
    if a.payment:
        if not site.is_web_address(a.payment):
            raise lean.LeanError("--payment should be an https:// address")
        optional["payment"] = a.payment
    axioms = lean.check_axioms(a.axiom or lean.STANDARD_AXIOMS)
    source = read(a.file)
    r = lean.vet(source, a.theorem, a.project, a.budget, a.timeout, dependencies_only=True, memory=memory_limit(a))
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
        **optional,
        "theorem": r["theorem"],
        "statement": r["statement"],
        "statement_raw": r["statement_raw"],
        "fingerprint": r["fingerprint"],
        "source": source,
        "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
        "environment": r["environment"],
        "permitted_axioms": axioms,
        "definitions": r["definitions"],
        "examples": r.get("examples", []),
        "vet": {"tool": f"bountygate {__version__}", "budget": a.budget, "sandboxed": r["sandboxed"],
                "hypotheses": r["hypotheses"], "findings": r["findings"]},
        "accepted": accepted,
        "reviews_required": a.reviews,
        "reviews": [],
    }
    open_items = content_problems(bounty)
    if open_items:
        show_report(r)
        say("\nNot locked:")
        for p in open_items:
            say(f"  - {p}")
        return 1
    with alone(a.output):
        refuse_to_replace(a)  # again, because vetting takes a while
        save(a.output, bounty)
    say(f"Locked {bounty['id']} in {a.output}. It needs {count(a.reviews, 'approving review')} before it goes live.")
    say(f"  terms {terms(bounty)}")
    show_axioms(bounty)
    return 0


def cmd_review(a) -> int:
    if len(a.reads_as.split()) < 5:
        raise lean.LeanError("--reads-as should restate the Lean statement in your own words")
    if not person(a.by):
        raise lean.LeanError("--by should name the reviewer")
    b = load(a.bounty)
    review = {
        "by": a.by, "date": dt.date.today().isoformat(), "fingerprint": b["fingerprint"], "terms": terms(b),
        "verdict": "reject" if a.reject else "approve", "reads_as": a.reads_as,
    }
    if a.sign:  # this may ask for a passphrase, so do it before keeping others out
        review["signature"] = signing.sign(signed_text(review), a.sign)
    with alone(a.bounty):
        b = load(a.bounty)
        if terms(b) != review["terms"]:
            raise lean.LeanError("the bounty changed while you were reviewing it, so look at it again")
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
    say(f"{b['id']}  {b.get('title') or b['theorem']}")
    say(f"  terms {terms(b)}")
    if "informal" in b:
        say(f"  in words: {b['informal']}")
    if b.get("statement"):
        say(f"  in Lean:  {b['statement']}")
    for e in b.get("examples", []):
        say(f"  example: {e['statement']}" + ("" if e["status"] == "holds" else f" ({e['status']})"))
    if "deadline" in b:
        say(f"  deadline: {b['deadline']}")
    if "payment" in b:
        say(f"  payment: {b['payment']}")
    show_axioms(b)
    for code, reason in b["accepted"].items():
        say(f"  ! accepted {code}: \"{reason}\"")
    for r in b["reviews"]:
        signed = "" if not a.signers else " (signed)" if is_signed(r, a.signers) else " (NOT SIGNED)"
        say(f"  {r['verdict']} by {r['by']}{signed}: \"{r['reads_as']}\"")
    for p in todo:
        say(f"  - {p}")
    say("NOT READY" if todo else "READY to publish")
    return 1 if todo else 0


def vet_again(a, b: dict, strict=False) -> list[str]:
    """Why the locked statement should not have been locked. What vetting reported is only what the file says.

    A version of this tool that has learned to give a new warning should not void old bounties, so warnings only
    count if `strict`."""
    # Whoever wrote the file chose its budget, and with a tiny one hardly anything is found.
    budget = max(b["vet"].get("budget", 0), lean.BUDGET)
    now = lean.vet(b["source"], b["theorem"], a.project, budget, a.timeout,
                   version=b["environment"]["lean"], dependencies_only=True, memory=memory_limit(a))
    if now["fingerprint"] != b["fingerprint"]:
        raise lean.LeanError("the locked source no longer matches its fingerprint, so the file was edited")
    # This is what reviewers were shown.
    forged = [f"the {name} in the file is not what Lean reports" for name in ("statement", "statement_raw", "definitions")
              if name in b and b[name] != now[name]]
    if "examples" in b and [(e["name"], e["statement"]) for e in b["examples"]] != [(e["name"], e["statement"]) for e in now["examples"]]:
        forged.append("the examples in the file are not the ones that Lean reports")
    if strict:
        return forged + content_problems({**b, "vet": {**b["vet"], "findings": now["findings"]}})
    # Code that nobody has accepted can also forge what this second look says.
    return forged + [f"{f['code']}: {f['message']}" for f in now["findings"]
                     if is_hard_blocker(f) or (f["code"] == "runs-code" and "runs-code" not in b["accepted"])]


def judge(a, b: dict, solution: str) -> dict:
    """Judge a proof as someone who is about to pay for it should, and return the verdict."""
    trial = a.even_if_not_ready or a.trust_lock or a.inadvisably_no_sandbox
    if a.sign and trial:
        raise lean.LeanError("a signed verdict has to come from a full check, so it cannot skip any part")
    if a.sign and not Path(a.sign).exists():
        raise lean.LeanError(f"there is no key at {a.sign}")  # before judging, which can take long
    if a.terms and a.terms != terms(b):
        raise lean.LeanError(f"these are not the terms that were published: the file has {terms(b)}")
    todo = problems(b, a.signers)
    if todo and not a.even_if_not_ready:
        raise lean.LeanError("this bounty is not ready, so nothing can be paid on it: " + "; ".join(todo))
    if b["environment"]["packages"] and not a.project:
        raise lean.LeanError("this bounty has dependencies: pass --project with a built copy of them")
    if not a.trust_lock:
        found = vet_again(a, b)
        if found and not a.even_if_not_ready:
            raise lean.LeanError("this bounty does not pass vetting, so nothing can be paid on it: " + "; ".join(found))
    r = lean.compare(b, solution, a.project, a.paranoid, a.inadvisably_no_sandbox, a.timeout, memory_limit(a))
    r["bounty"], r["fingerprint"], r["terms"] = b["id"], b["fingerprint"], terms(b)
    r["reviews_signed"] = bool(a.signers)
    r["solution_sha256"] = hashlib.sha256(solution.encode()).hexdigest()
    r["judged"], r["tool"], r["trial"] = submissions.show_time(submissions.now()), f"bountygate {__version__}", trial
    return r


def finish(a, b: dict, r: dict) -> int:
    """Sign, save and show a verdict."""
    if a.sign:
        r["signature"] = signing.sign(canonical_json(r), a.sign, signing.VERDICT)
    if a.verdict:
        Path(a.verdict).write_text(json.dumps(r, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    if a.json:
        print(json.dumps(r, indent=2, ensure_ascii=False))
    else:
        say(("ACCEPTED" if r["accepted"] else "REJECTED") + f"  {b['id']}  {b['theorem']}")
        for x in r["reasons"]:
            say(f"  ✗ {x['message']}")
            for line in x["detail"].splitlines()[:8]:
                say(f"      {line}")
        show_axioms(b)
        if r["accepted"]:
            say(f"  checked by: {', '.join(r['kernels'])}")
        if not r["sandboxed"]:
            say("  ! ran without a sandbox, so do not rely on this for a payout")
    return 0 if r["accepted"] else 1


def cmd_check(a) -> int:
    b = load(a.bounty)
    return finish(a, b, judge(a, b, read(a.solution)))


def cmd_verify(a) -> int:
    r = read_json(a.verdict, "a verdict")
    if not isinstance(r.get("signature"), str) or not isinstance(r.get("accepted"), bool):
        raise lean.LeanError("this is not a signed verdict")
    who = signing.signed_by(canonical_json({k: v for k, v in r.items() if k != "signature"}), r["signature"], a.signers, signing.VERDICT)
    if not who:
        raise lean.LeanError(f"nobody in {a.signers} signed this verdict, or it was changed since")
    if a.terms and r["terms"] != a.terms:
        raise lean.LeanError(f"this verdict is about a bounty with other terms: {r['terms']}")
    if a.solution and r["solution_sha256"] != hashlib.sha256(read(a.solution).encode()).hexdigest():
        raise lean.LeanError("this verdict is about another solution")
    say(("ACCEPTED" if r["accepted"] else "REJECTED") + f"  {r['bounty']}  judged {r['judged']}, signed by {who}")
    say(f"  terms {r['terms']}")
    say(f"  solution sha256:{r['solution_sha256']}" + (f", handed in by {r['by']}" if "by" in r else ""))
    return 0 if r["accepted"] else 1


def read_json(path, what: str) -> dict:
    try:
        data = json.loads(read(path))
    except (ValueError, RecursionError):
        data = None
    if not isinstance(data, dict):
        raise lean.LeanError(f"{path} is not {what}")
    return data


def log_path(a) -> Path:
    return Path(a.log) if a.log else Path(a.bounty).with_suffix(".log.jsonl")


def cmd_seal(a) -> int:
    b = load(a.bounty)
    kept = submissions.seal(terms(b), a.by, read(a.solution))
    out = Path(a.output or a.solution + ".seal.json")
    # Whoever has this file can open the seal, so only its owner may read it.
    try:
        with open(os.open(out, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600), "w", encoding="utf-8") as f:
            f.write(json.dumps(kept, indent=2, ensure_ascii=False) + "\n")
    except FileExistsError:
        raise lean.LeanError(f"{out} already exists, and replacing it could make an earlier seal impossible to open") from None
    print(kept["seal"])
    say(f"Send this seal and your name to whoever runs the bounty. Keep {out} secret, and do not change {a.solution}.", file=sys.stderr)
    say(f"Show both within {count(submissions.reveal_days(b), 'day')} of handing in the seal. If you have not yet, run `bountygate check` first.",
        file=sys.stderr)
    return 0


def cmd_submit(a) -> int:
    b = load(a.bounty)
    todo = problems(b, a.signers)
    if todo:
        raise lean.LeanError("this bounty is not ready: " + "; ".join(todo))
    path = log_path(a)
    with alone(path):
        log = submissions.start(path, b, terms(b))
        entry = submissions.add_seal(log, b, a.seal, a.by)
    say(f"Seal {entry['number']} by {a.by} was received at {entry['time']}.")
    say(f"  receipt {entry['hash']}")
    say(f"  the proof has to be shown before {submissions.show_time(submissions.open_until(b, entry))}")
    return 0


def cmd_reveal(a) -> int:
    b, kept, solution = load(a.bounty), read_json(a.seal, "a file made by `bountygate seal`"), read(a.solution)
    path = log_path(a)
    if not path.exists():
        raise lean.LeanError(f"there is no log at {path}")
    log = submissions.start(path, b, terms(b))
    entry = submissions.find_seal(log, kept)
    submissions.may_open(log, b, entry)
    if hashlib.sha256(solution.encode()).hexdigest() != kept["solution_sha256"]:
        raise lean.LeanError("this is not the solution that was sealed")
    a.even_if_not_ready = a.trust_lock = a.inadvisably_no_sandbox = False
    r = judge(a, b, solution)
    with alone(path):
        log = submissions.start(path, b, terms(b))
        if any(e["kind"] == "reveal" and e["seal_number"] == entry["number"] for e in log.entries):
            raise lean.LeanError("this seal was opened already")
        log.add("reveal", seal_number=entry["number"], accepted=r["accepted"], solution_sha256=r["solution_sha256"])
    r["by"], r["seal"], r["received"], r["log_head"] = entry["by"], entry["seal"], entry["time"], log.head
    status = finish(a, b, r)
    if not a.json:
        show_standing(submissions.standing(log, b))
    return status


def show_standing(now: dict):
    w = now["winner"]
    if not w:
        say("Nobody has won yet.")
    elif now["final"]:
        say(f"WINNER: {w['by']}, with seal {w['number']} from {w['time']}")
    else:
        say(f"{w['by']} is ahead with seal {w['number']}, but these earlier seals can still be opened: "
            + ", ".join(map(str, now["waiting_for"])))


def cmd_submissions(a) -> int:
    b, path = load(a.bounty), log_path(a)
    if not path.exists():
        raise lean.LeanError(f"there is no log at {path}")
    log = submissions.start(path, b, terms(b))
    for receipt in a.receipt or []:
        if receipt not in [e["hash"] for e in log.entries]:
            raise lean.LeanError(f"the log does not contain {receipt}, so it was rewritten since that was handed out")
    now = submissions.standing(log, b)
    if a.json:
        print(json.dumps({"bounty": b["id"], "terms": log.terms, "head": log.head, **now}, indent=2, ensure_ascii=False))
    else:
        for r in now["submissions"]:
            until = f", until {r['open_until']}" if r["state"] == "sealed" else ""
            say(f"  {r['number']}  {r['time']}  {r['by']}  {r['state']}{until}")
        show_standing(now)
        say(f"  head {log.head}")
    return 0 if now["final"] else 1


def cmd_site(a) -> int:
    items, wrong = site.read_folder(a.folder, a.signers)
    new = [i.name for i in items]
    if a.before:
        new, more, added = site.changes(a.before, a.folder)
        wrong += more
        for line in added:
            say(f"  + {line}")
    if a.vet:
        for item in items:
            if item.name in new and not item.wrong:
                say(f"vetting {item.name}")
                try:
                    if item.bounty["environment"]["packages"] and not a.project:
                        raise lean.LeanError("this bounty has dependencies: pass --project with a built copy of them")
                    wrong += [f"{item.name}: {w}" for w in vet_again(a, item.bounty, strict=True)]
                except lean.LeanError as e:
                    wrong.append(f"{item.name}: {e}")
    for w in wrong:
        say(f"  ✗ {w}")
    for i in items:
        say(f"  {i.state:8} {i.name}  {i.title}")
    if wrong:
        say(f"{count(len(wrong), 'problem')} to fix" + (", so nothing was written" if a.output else ""))
        return 1
    if a.output:
        site.write(items, a.output, a.title)
        say(f"wrote {Path(a.output) / 'index.html'}")
    return 0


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
        q.add_argument("--memory", type=amount, metavar="GB",
                       help="stop Lean when it uses more than this (default: 80%% of the machine; 0 for no limit; needs Linux)")

    def signed_only(q):
        q.add_argument("--signers", metavar="FILE", help="only count approvals signed by these people (allowed_signers format)")

    for name, fn, text in (("vet", cmd_vet, "look for problems in a statement"),
                           ("lock", cmd_lock, "vet a statement and freeze it as a bounty file")):
        q = sub.add_parser(name, help=text)
        q.add_argument("file")
        q.add_argument("theorem", nargs="?")
        q.add_argument("--budget", type=positive, default=lean.BUDGET, help="heartbeats (thousands) per tactic")
        lean_options(q)
        q.set_defaults(fn=fn)
        if name == "vet":
            q.add_argument("--json", action="store_true")
        else:
            q.add_argument("-o", "--output", default="bounty.json")
            q.add_argument("--title", default="")
            q.add_argument("--informal", metavar="TEXT", help="the problem in ordinary words, or @FILE to read them from a file")
            q.add_argument("--reward", type=amount)
            q.add_argument("--currency", default="USD")
            q.add_argument("--reviews", type=not_negative, default=2, help="approving reviews needed (default 2)")
            q.add_argument("--deadline", metavar="DATE", help="when the last seal is taken, as in 2030-12-31 or 2030-12-31T18:00Z")
            q.add_argument("--reveal-days", type=positive, metavar="N", help="days between handing in a seal and showing the proof (default 14)")
            q.add_argument("--payment", metavar="URL", help="where the reward is held or paid, such as a page at a payment provider")
            q.add_argument("--accept", action="append", metavar="CODE=REASON")
            q.add_argument("--axiom", action="append", help="allowed axiom, instead of the standard three (repeat)")
            q.add_argument("--force", action="store_true", help="replace an existing bounty file and its reviews")

    q = sub.add_parser("opinion", help="ask a language model what a statement says (sends the file to Anthropic's API)")
    q.add_argument("file", help="a Lean file or a bounty file")
    q.add_argument("theorem", nargs="?")
    q.add_argument("--informal", metavar="TEXT", help="the problem in ordinary words, or @FILE, to compare with")
    q.add_argument("--model", help=f"the model to ask (default: the environment variable {opinion.MODEL})")
    q.add_argument("--json", action="store_true")
    q.set_defaults(fn=cmd_opinion)

    q = sub.add_parser("batch", help="vet every theorem in many files or folders whose proof is `sorry`")
    q.add_argument("--proved", action="store_true", help="also vet the theorems that are proved")
    q.add_argument("paths", nargs="+", metavar="path")
    q.add_argument("--budget", type=positive, default=lean.BUDGET, help="heartbeats (thousands) per tactic")
    lean_options(q)
    q.add_argument("--jobs", type=positive, help="files to vet at the same time")
    q.add_argument("--fail-on", choices=["blocker", "warning", "never"], default="blocker", help="what makes the exit code 1")
    q.add_argument("--json", metavar="FILE", help="write the full reports there (- for standard output)")
    q.add_argument("--markdown", metavar="FILE", help="write a summary for a pull request there")
    q.add_argument("--github", action="store_true", help="also show the findings next to the code on GitHub")
    q.set_defaults(fn=cmd_batch)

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

    def judging(q):
        lean_options(q)
        q.add_argument("--terms", metavar="HASH", help="refuse unless these are the bounty's terms")
        signed_only(q)
        q.add_argument("--json", action="store_true")
        q.add_argument("--paranoid", action="store_true", help="also run the independent kernels bundled with Lean")
        q.add_argument("--verdict", metavar="FILE", help="also save the verdict there")
        q.add_argument("--sign", metavar="KEY", help="sign the verdict with this SSH key")

    q = sub.add_parser("check", help="judge a submitted proof with `lake comparator`")
    q.add_argument("bounty")
    q.add_argument("solution")
    judging(q)
    q.add_argument("--even-if-not-ready", action="store_true", help="judge anyway, for a trial run (never for a payout)")
    q.add_argument("--trust-lock", action="store_true", help="skip vetting the locked statement again")
    q.add_argument("--inadvisably-no-sandbox", action="store_true", help="let the submission's code run with your permissions")
    q.set_defaults(fn=cmd_check)

    q = sub.add_parser("verify", help="check who signed a verdict")
    q.add_argument("verdict")
    q.add_argument("--signers", metavar="FILE", required=True, help="the judges you trust (allowed_signers format)")
    q.add_argument("--terms", metavar="HASH", help="refuse unless it is about these terms")
    q.add_argument("--solution", metavar="FILE", help="refuse unless it is about this solution")
    q.set_defaults(fn=cmd_verify)

    def logged(q):
        q.add_argument("--log", metavar="FILE", help="the log of submissions (default: next to the bounty, ending in .log.jsonl)")

    q = sub.add_parser("seal", help="for solvers: prove that you have a proof without showing it")
    q.add_argument("bounty")
    q.add_argument("solution")
    q.add_argument("--by", required=True, metavar="NAME")
    q.add_argument("-o", "--output", metavar="FILE", help="where to keep the secret (default: next to the solution)")
    q.set_defaults(fn=cmd_seal)

    q = sub.add_parser("submit", help="for hosts: write a seal into the log")
    q.add_argument("bounty")
    q.add_argument("seal")
    q.add_argument("--by", required=True, metavar="NAME")
    signed_only(q)
    logged(q)
    q.set_defaults(fn=cmd_submit)

    q = sub.add_parser("reveal", help="for hosts: open a seal, judge the proof and write the result into the log")
    q.add_argument("bounty")
    q.add_argument("solution")
    q.add_argument("seal", help="the file that `bountygate seal` made")
    judging(q)
    logged(q)
    q.set_defaults(fn=cmd_reveal)

    q = sub.add_parser("submissions", help="show who was first (exits with 0 once there is a final winner)")
    q.add_argument("bounty")
    q.add_argument("--receipt", action="append", metavar="HASH", help="refuse if the log no longer contains this (repeat)")
    q.add_argument("--json", action="store_true")
    logged(q)
    q.set_defaults(fn=cmd_submissions)

    q = sub.add_parser("site", help="check a folder of bounties, and make web pages from it")
    q.add_argument("folder")
    q.add_argument("-o", "--output", metavar="FOLDER", help="write the pages there (without it, only check)")
    q.add_argument("--title", default="Lean bounties", help="the name of the site")
    q.add_argument("--before", metavar="FOLDER", help="an earlier copy: refuse if entries in a log of submissions were lost since")
    q.add_argument("--vet", action="store_true", help="vet each bounty again (with --before, only new and changed ones)")
    lean_options(q)
    signed_only(q)
    q.set_defaults(fn=cmd_site)
    return p


def main(argv=None) -> int:
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(errors="backslashreplace")
    a = build_parser().parse_args(argv)
    try:
        return a.fn(a)
    except (lean.LeanError, OSError, json.JSONDecodeError, UnicodeDecodeError) as e:
        say(f"error: {e}", file=sys.stderr)
    except Exception:
        # Python would exit with 1 here, and 1 means "rejected".
        traceback.print_exc()
        say("error: this is a bug in bountygate, not a verdict", file=sys.stderr)
    return 2
