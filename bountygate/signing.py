"""Signed reviews, with the SSH keys that people already have (`ssh-keygen -Y`)."""

from __future__ import annotations

import subprocess
import tempfile
from pathlib import Path

from .lean import LeanError

# Part of what is signed, so that a signature made for something else cannot be passed off as a review.
NAMESPACE = "bountygate"


def _ssh_keygen(*args, text: str):
    try:
        return subprocess.run(["ssh-keygen", "-Y", *map(str, args)], input=text.encode(),
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    except FileNotFoundError:
        raise LeanError("`ssh-keygen` was not found. Signed reviews need OpenSSH 8.2 or later")


def sign(text: str, key) -> str:
    """Sign with a private key file, or with a public key file whose private half is in ssh-agent."""
    if not Path(key).exists():
        raise LeanError(f"there is no key at {key}")
    out = _ssh_keygen("sign", "-f", key, "-n", NAMESPACE, text=text)
    if out.returncode != 0 or not out.stdout:
        raise LeanError("could not sign the review: " + out.stderr.decode(errors="replace").strip())
    return out.stdout.decode()


def is_signed_by(text: str, signature: str, who: str, signers) -> bool:
    """Is this `who`'s signature, according to `signers`, a file in OpenSSH's allowed_signers format?"""
    with tempfile.NamedTemporaryFile("w", suffix=".sig") as f:
        f.write(signature)
        f.flush()
        out = _ssh_keygen("verify", "-f", signers, "-I", who, "-n", NAMESPACE, "-s", f.name, text=text)
    return out.returncode == 0
