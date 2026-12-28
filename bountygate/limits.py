"""Stop a program, and everything it started, when it takes too long or uses too much memory.

The kernel's own limits do not fit: Lean reserves far more address space than it uses, and control
groups need rights that an ordinary user may not have. So this looks at the memory in use instead."""

from __future__ import annotations

import os
import signal
import subprocess
import threading
from pathlib import Path

GB = 2**30
PROC = Path("/proc")


class TooMuchMemory(Exception):
    pass


def machine_memory() -> int | None:
    """Bytes of memory that this machine or container has, or None where that cannot be told."""
    found = []
    for file in ("/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory/memory.limit_in_bytes"):
        try:
            found.append(int(Path(file).read_text()))
        except (OSError, ValueError):
            pass
    try:
        found.append(os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE"))
    except (OSError, ValueError, AttributeError):
        pass
    return min(found, default=None)


def family(pid: int) -> list[int]:
    """The process and everything it started, directly or not."""
    parents = {}
    for entry in PROC.iterdir():
        if entry.name.isdigit():
            try:
                # The second field is the program's name in brackets, and may itself contain brackets and spaces.
                parents[int(entry.name)] = int((entry / "stat").read_bytes().rpartition(b")")[2].split()[1])
            except (OSError, IndexError, ValueError):
                pass
    out = [pid]
    for p in out:
        out += [child for child, parent in parents.items() if parent == p]
    return out


def memory_used(pid: int) -> int:
    """Bytes that only this family uses. Library files that Lean maps are shared and can be dropped, so they do not count."""
    total = 0
    for p in family(pid):
        try:
            for line in (PROC / str(p) / "status").read_text(errors="replace").splitlines():
                if line.startswith(("RssAnon:", "RssShmem:", "VmSwap:")):
                    total += int(line.split()[1]) * 1024
        except (OSError, ValueError, IndexError):
            pass
    return total


def kill(process: subprocess.Popen):
    everyone = family(process.pid) if PROC.is_dir() else [process.pid]
    for p in everyone:
        try:
            os.kill(p, signal.SIGKILL)
        except OSError:
            pass


def run(cmd, timeout: float, memory: float | None = None, **options) -> subprocess.CompletedProcess:
    """Like `subprocess.run`, with a limit in bytes on the memory that the whole family uses."""
    too_much = threading.Event()
    done = threading.Event()

    def watch():
        while not done.wait(0.2):
            if memory_used(process.pid) > memory:
                too_much.set()
                kill(process)
                return

    with subprocess.Popen(cmd, **options) as process:
        watcher = threading.Thread(target=watch, daemon=True)
        if memory and PROC.is_dir():
            watcher.start()
        try:
            out, err = process.communicate(timeout=timeout)
        except BaseException:  # also when somebody presses Ctrl-C
            kill(process)
            raise
        finally:
            done.set()
            if watcher.ident:
                watcher.join()
    if too_much.is_set():
        raise TooMuchMemory
    return subprocess.CompletedProcess(process.args, process.returncode, out, err)
