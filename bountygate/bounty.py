"""The bounty file: loading, saving, and what has to be true before it can go live."""

from __future__ import annotations

import contextlib
import hashlib
import json
import os
import re
import shutil
import unicodedata
from pathlib import Path

from . import lean, signing

SCHEMA = "bountygate/1"
SCHEMA_FILE = Path(__file__).resolve().parent / "bounty.schema.json"
# A bounty for an easy theorem can be a deliberate choice. A false or vacuous one cannot.
ACCEPTABLE_BLOCKERS = {"trivial", "known"}
# These say what a bounty is called and what it is worth, not what has to be proved.
LABELS = {"title", "reward"}

KINDS = {"object": dict, "array": list, "string": str, "integer": int, "number": (int, float), "null": type(None), "boolean": bool}


def printable(text: str) -> str:
    """Without the characters that could redraw the terminal."""
    return "".join(c if c.isprintable() or c in "\n\t" else "\N{REPLACEMENT CHARACTER}" for c in text)


def count(n: int, thing: str) -> str:
    return f"{n} {thing}" + ("" if n == 1 else "s")


def validate(value, schema: dict, where: str):
    """Check `value` against the part of JSON Schema that bounty.schema.json uses."""
    def bad(what):
        raise lean.LeanError(f"not a valid bounty file: {where} {what}")

    kinds = schema.get("type", [])
    kinds = [kinds] if isinstance(kinds, str) else kinds
    if kinds and not any(isinstance(value, KINDS[k]) and (k == "boolean") == isinstance(value, bool) for k in kinds):
        bad("should have type " + " or ".join(kinds))
    if "const" in schema and value != schema["const"]:
        bad(f"should be {schema['const']!r}")
    if "enum" in schema and value not in schema["enum"]:
        bad("should be one of " + ", ".join(schema["enum"]))
    if isinstance(value, str):
        if "pattern" in schema and not re.search(schema["pattern"], value):
            bad("is malformed")
        if len(value) < schema.get("minLength", 0):
            bad("is empty")
    if isinstance(value, (int, float)) and value < schema.get("minimum", value):
        bad(f"should be at least {schema['minimum']}")
    if isinstance(value, (int, float)) and value > schema.get("maximum", value):
        bad(f"should be at most {schema['maximum']}")
    if isinstance(value, list):
        for i, item in enumerate(value):
            validate(item, schema.get("items", {}), f"{where}[{i}]")
    if isinstance(value, dict):
        for key in schema.get("required", []):
            if key not in value:
                bad(f"has no `{key}`")
        for key, item in value.items():
            rule = schema.get("properties", {}).get(key, schema.get("additionalProperties", {}))
            validate(item, rule, f"{where}.{key}")


def _no_repeats(pairs) -> dict:
    """Programs disagree about which of two equal keys counts, so they could read different bounties."""
    if len(dict(pairs)) != len(pairs):
        raise ValueError("a key appears twice in the same object")
    return dict(pairs)


def load(path) -> dict:
    try:
        data = json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=_no_repeats)
        canonical_json(data).encode()  # fails for what cannot be hashed: NaN, infinity and broken Unicode
    except (ValueError, RecursionError) as e:
        raise lean.LeanError(f"not a valid bounty file: {e}") from None
    validate(data, json.loads(SCHEMA_FILE.read_text(encoding="utf-8")), "the file")
    return data


@contextlib.contextmanager
def alone(path):
    """Keep other `bountygate` processes from changing the file between reading and saving it.

    Without this, two people who review at the same moment can lose one of the reviews, perhaps a rejection.
    The lock is on the folder, because saving replaces the file."""
    folder = os.open(Path(path).resolve().parent, os.O_RDONLY)
    try:
        # Some network file systems have no locks. Saving is still done in one step there.
        with contextlib.suppress(ImportError, OSError):
            import fcntl
            fcntl.flock(folder, fcntl.LOCK_EX)
        yield
    finally:
        os.close(folder)


def save(path, data: dict):
    """Replace the file in one step, so a crash cannot leave half a bounty behind."""
    path = Path(path).resolve()
    part = path.with_name(f".{path.name}.{os.getpid()}")
    try:
        part.write_text(json.dumps(data, indent=2, ensure_ascii=False, allow_nan=False) + "\n", encoding="utf-8")
        if path.exists():
            shutil.copymode(path, part)
        os.replace(part, path)
    finally:
        part.unlink(missing_ok=True)


def canonical_json(value) -> str:
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False)


def terms(bounty: dict) -> str:
    """Hash of everything that decides what must be proved and how it is judged.

    The fingerprint covers the statement alone. This also covers the allowed axioms, the Lean
    version, the findings and the reasons for accepting them. Reviews approve this hash."""
    frozen = {k: v for k, v in bounty.items() if k not in LABELS | {"reviews"}}
    return "sha256:" + hashlib.sha256(canonical_json(frozen).encode()).hexdigest()


def signed_text(review: dict) -> str:
    """What a reviewer signs: the whole review, which includes the terms."""
    return canonical_json({k: v for k, v in review.items() if k != "signature"})


def person(name: str) -> str:
    """The same for every way of typing one name: spacing, capitals, accents and invisible characters."""
    shown = "".join(c for c in unicodedata.normalize("NFKC", name) if unicodedata.category(c) != "Cf")
    return " ".join(shown.split()).casefold()


def is_signed(review: dict, signers) -> bool:
    return "signature" in review and signing.is_signed_by(signed_text(review), review["signature"], review["by"], signers)


def is_hard_blocker(finding: dict) -> bool:
    return finding["severity"] == "blocker" and finding["code"] not in ACCEPTABLE_BLOCKERS


def content_problems(bounty: dict) -> list[str]:
    """What is wrong with the bounty itself, leaving reviews aside."""
    out = []
    accepted = bounty["accepted"]
    for f in bounty["vet"]["findings"]:
        if is_hard_blocker(f) or (f["severity"] == "blocker" and f["code"] not in accepted):
            out.append(f"{f['code']}: {f['message']}")
        if f["severity"] == "warning" and f["code"] not in accepted:
            line = f"{f['code']} has no answer"
            if line not in out:
                out.append(line)
    if hashlib.sha256(bounty["source"].encode()).hexdigest() != bounty["source_sha256"]:
        out.append("the Lean source was changed after locking")
    if bounty["id"] != "bg-" + bounty["fingerprint"].split(":")[1][:12]:
        out.append("the id does not belong to this fingerprint")
    try:
        lean.check_axioms(bounty["permitted_axioms"])
    except lean.LeanError as e:
        out.append(str(e))
    return out


def problems(bounty: dict, signers=None) -> list[str]:
    """Why this bounty is not ready to publish. An empty list means it is.

    With `signers`, an approval only counts if its reviewer signed it."""
    if signers and not Path(signers).is_file():
        raise lean.LeanError(f"there is no signers file at {signers}")
    out = content_problems(bounty)
    now = terms(bounty)
    latest, stale, unsigned = {}, 0, 0
    for r in bounty["reviews"]:
        # An approval lapses when anything changes. A rejection of this statement stands until its author approves.
        rejects = r["verdict"] == "reject" and r["fingerprint"] == bounty["fingerprint"]
        if not rejects and r.get("terms") != now:
            stale += 1
        elif not rejects and signers and not is_signed(r, signers):
            unsigned += 1
        else:
            latest[person(r["by"])] = r
    rejected = [r["by"] for r in latest.values() if r["verdict"] == "reject"]
    approved = [r for r in latest.values() if r["verdict"] == "approve"]
    if rejected:
        out.append("rejected by " + ", ".join(rejected))
    # With signers, one of them has to stand behind these terms, or an edit to `reviews_required` could remove them all.
    required = max(bounty["reviews_required"], 1 if signers else 0)
    missing = required - len(approved)
    if missing > 0:
        line = f"needs {count(missing, 'more approving review')}"
        ignored = [f"{count(n, 'review')} {why}" for n, why in
                   ((stale, "of different terms"), (unsigned, "without a valid signature")) if n]
        if ignored:
            line += f" (not counting {' and '.join(ignored)})"
        out.append(line)
    return out
