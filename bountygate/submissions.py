"""Who solved it first: sealed submissions, and a log of them that cannot be rewritten unnoticed.

Whoever sends a proof to be judged shows it to somebody, who could then claim it. So a solver first sends a
seal, which is a hash that gives nothing away, and shows the proof later. The first seal counts.

The host keeps the log, a file with one JSON object per line. Each line contains the hash of the one before it,
so changing, removing or reordering a line changes every later hash. Publishing the last hash, the `head`, now and
then lets anybody notice. The times in the log are the host's word."""

from __future__ import annotations

import datetime as dt
import hashlib
import json
import os
import re
import secrets
from pathlib import Path

from .bounty import _no_repeats, canonical_json, person
from .lean import LeanError

SCHEMA = "bountygate-log/1"
DEFAULT_REVEAL_DAYS = 14
KINDS = {"open", "seal", "reveal"}


def digest(value) -> str:
    return "sha256:" + hashlib.sha256(canonical_json(value).encode()).hexdigest()


def now() -> dt.datetime:
    return dt.datetime.now(dt.timezone.utc).replace(microsecond=0)


def show_time(t: dt.datetime) -> str:
    return t.astimezone(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def read_time(text: str) -> dt.datetime:
    """An ISO date or time. A date alone means the end of that day, and without a zone it is UTC."""
    try:
        if re.fullmatch(r"\d{4}-\d\d-\d\d", text):
            return dt.datetime.fromisoformat(text + "T23:59:59+00:00")
        t = dt.datetime.fromisoformat(re.sub(r"Z$", "+00:00", text))
    except ValueError:
        raise LeanError(f"not a date or time: {text}") from None
    return t if t.tzinfo else t.replace(tzinfo=dt.timezone.utc)


def seal(terms: str, by: str, solution: str) -> dict:
    """What a solver keeps to open the seal later. Only `seal` and `by` are sent now.

    The secret keeps others from testing whether a proof they guess is the sealed one."""
    if not person(by):
        raise LeanError("--by should name the solver")
    kept = {"terms": terms, "by": by, "solution_sha256": hashlib.sha256(solution.encode()).hexdigest(),
            "secret": secrets.token_hex(32)}
    return {**kept, "seal": seal_of(kept)}


def seal_of(kept: dict) -> str:
    # The name and the terms are inside, so nobody can hand in the same seal as their own or for another bounty.
    return digest([kept[k] for k in ("terms", "by", "solution_sha256", "secret")])


class Log:
    """The log file. Reading it checks every hash in it."""

    def __init__(self, path):
        self.path = Path(path)
        self.entries: list[dict] = []
        if self.path.exists():
            before = None
            for number, line in enumerate(self.path.read_text(encoding="utf-8").rstrip("\n").split("\n"), 1):
                try:
                    entry = json.loads(line, object_pairs_hook=_no_repeats)
                    body = {k: v for k, v in entry.items() if k != "hash"}
                    good = entry["hash"] == digest(body) and entry["before"] == before and entry["kind"] in KINDS
                    good = good and entry["number"] == number and (entry["kind"] == "open") == (number == 1)
                    good = good and (not self.entries or read_time(entry["time"]) >= read_time(self.entries[-1]["time"]))
                except (ValueError, KeyError, TypeError, AttributeError, RecursionError, LeanError):
                    good = False
                if not good:
                    raise LeanError(f"{self.path} was changed: line {number} does not follow from the ones before it")
                before = entry["hash"]
                self.entries.append(entry)
            if not self.entries or self.entries[0].get("schema") != SCHEMA:
                raise LeanError(f"{self.path} is not a log of submissions")

    @property
    def head(self) -> str:
        return self.entries[-1]["hash"]

    @property
    def terms(self) -> str:
        return self.entries[0]["terms"]

    def add(self, kind: str, time: dt.datetime | None = None, **content) -> dict:
        entry = {"number": len(self.entries) + 1, "kind": kind, "time": show_time(time or now()),
                 "before": self.head if self.entries else None, **content}
        if self.entries and read_time(entry["time"]) < read_time(self.entries[-1]["time"]):
            raise LeanError("this computer's clock is behind the last entry in the log")
        entry["hash"] = digest(entry)
        # One write of one line at the end, so that what is there already stays whatever happens.
        with open(self.path, "ab+") as f:
            if f.tell():
                f.seek(-1, os.SEEK_END)
                if f.read() != b"\n":  # an editor may have removed it
                    f.write(b"\n")
            f.write(canonical_json(entry).encode() + b"\n")
        self.entries.append(entry)
        return entry


def start(path, bounty: dict, terms: str) -> Log:
    """The log at `path`, which has to belong to these terms, or a new one."""
    log = Log(path)
    if not log.entries:
        log.add("open", schema=SCHEMA, bounty=bounty["id"], terms=terms)
    if log.terms != terms:
        raise LeanError(f"{path} belongs to a bounty with other terms")
    return log


def reveal_days(bounty: dict) -> int:
    return bounty.get("reveal_days", DEFAULT_REVEAL_DAYS)


def deadline(bounty: dict) -> dt.datetime | None:
    return read_time(bounty["deadline"]) if bounty.get("deadline") else None


def add_seal(log: Log, bounty: dict, value: str, by: str) -> dict:
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", value):
        raise LeanError("that is not a seal. `bountygate seal` prints one")
    if not person(by):
        raise LeanError("--by should name the solver")
    # Somebody else may hand in a copy, which they cannot open. That must not keep the real one out.
    if any(e["kind"] == "seal" and e["seal"] == value and person(e["by"]) == person(by) for e in log.entries):
        raise LeanError("this seal is in the log already")
    end = deadline(bounty)
    if end and now() > end:
        raise LeanError(f"the deadline was {show_time(end)}")
    return log.add("seal", seal=value, by=by)


def find_seal(log: Log, kept: dict) -> dict:
    """The entry that these details open."""
    if any(not isinstance(kept.get(k), str) for k in ("terms", "by", "solution_sha256", "secret")):
        raise LeanError("this file does not have what is needed to open a seal")
    if kept["terms"] != log.terms:
        raise LeanError("this seal was made for other terms")
    value = seal_of(kept)
    for e in log.entries:
        if e["kind"] == "seal" and e["seal"] == value and person(e["by"]) == person(kept["by"]):
            return e
    raise LeanError(f"the log has no such seal from {kept['by']}")


def may_open(log: Log, bounty: dict, entry: dict):
    if any(e["kind"] == "reveal" and e["seal_number"] == entry["number"] for e in log.entries):
        raise LeanError("this seal was opened already")
    until = open_until(bounty, entry)
    if now() > until:
        raise LeanError(f"this seal could only be opened until {show_time(until)}")


def open_until(bounty: dict, entry: dict) -> dt.datetime:
    return read_time(entry["time"]) + dt.timedelta(days=reveal_days(bounty))


def standing(log: Log, bounty: dict, at: dt.datetime | None = None) -> dict:
    """What has become of every seal, and who has won, if that is certain yet.

    The earliest seal whose proof was accepted wins. That is final once every earlier seal has been opened or can
    no longer be, because until then one of those may turn out to hold a proof too."""
    at = at or now()
    opened = {e["seal_number"]: e["accepted"] for e in log.entries if e["kind"] == "reveal"}
    rows, winner, waiting = [], None, []
    for e in log.entries:
        if e["kind"] != "seal":
            continue
        until = open_until(bounty, e)
        if e["number"] in opened:
            state = "accepted" if opened[e["number"]] else "rejected"
        else:
            state = "sealed" if at <= until else "expired"
        rows.append({"number": e["number"], "by": e["by"], "time": e["time"], "state": state, "open_until": show_time(until)})
        if winner is None:
            if state == "accepted":
                winner = rows[-1]
            elif state == "sealed":
                waiting.append(rows[-1])
    return {"submissions": rows, "winner": winner, "final": winner is not None and not waiting,
            "waiting_for": [w["number"] for w in waiting] if winner else []}
