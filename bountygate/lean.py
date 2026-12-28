"""Everything that talks to a Lean installation."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import tempfile
import unicodedata
import uuid
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from . import limits

HERE = Path(__file__).resolve().parent
ENGINE = HERE / "BountyGate.lean"
BUDGET = 20000  # heartbeats (in thousands) for each tactic
CHALLENGE = "BountyChallenge"
STANDARD_AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
# The first version whose `lake comparator` can print the JSON report that `compare` reads.
FIRST_JUDGE = (4, 37)
LARGEST_REPORT = 64 * 2**20


class LeanError(Exception):
    """Lean could not be run, or rejected the file."""


class TimedOut(LeanError):
    pass


def _run(cmd, cwd=None, env=None, timeout=900, stderr=subprocess.STDOUT, memory=None):
    """Run a program and return what it printed. `memory` is a limit in GB."""
    try:
        return limits.run(
            [str(c) for c in cmd], timeout, memory and memory * limits.GB, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE, stderr=stderr, encoding="utf-8", errors="replace",
        )
    except FileNotFoundError:
        raise LeanError(f"`{cmd[0]}` was not found. Install Lean from https://lean-lang.org/install/")
    except subprocess.TimeoutExpired:
        raise TimedOut(f"Lean did not finish within {timeout} seconds")
    except limits.TooMuchMemory:
        raise LeanError(f"stopped, because Lean used more than {memory:g} GB of memory")


def check_name(name: str) -> str:
    """Names are pasted into Lean commands, so make sure that this is one name and nothing else."""
    if not re.fullmatch(r"(?:«[^«»\n]+»|[^\s«»\"(){}\[\]:,])+", name):
        raise LeanError(f"{name!r} is not a Lean name")
    return name


def check_axioms(names) -> list[str]:
    """Reject `sorryAx`: a bounty that permits it can be collected with `sorry`."""
    for name in names:
        if check_name(name).replace("«", "").replace("»", "") == "sorryAx":
            raise LeanError("`sorryAx` cannot be a permitted axiom: it would accept `sorry` as a proof")
    return list(names)


def can_judge(version: str) -> bool:
    found = re.match(r"(\d+)\.(\d+)", version)
    return bool(found) and tuple(map(int, found.groups())) >= FIRST_JUDGE


def check_judge(version: str):
    if not can_judge(version):
        raise LeanError(f"proofs can only be judged with Lean {'.'.join(map(str, FIRST_JUDGE))} or later, "
                        f"and this statement uses {version}")


class Toolchain:
    """The Lean that a project uses, or the default one if there is no project.

    With `version`, it has to be exactly that Lean. `elan` finds it if it is not the default."""

    def __init__(self, project: Path | None = None, version: str | None = None):
        self.project = Path(project).resolve() if project else None
        cwd = self.project or Path.cwd()
        out = _run(["lean", "--print-prefix"], cwd=cwd, env=elan_env(version) if version and not project else None)
        if out.returncode != 0 or not out.stdout.strip():
            raise LeanError(out.stdout.strip() or "`lean --print-prefix` printed nothing")
        self.prefix = Path(out.stdout.strip().splitlines()[-1])
        self.lean = self.prefix / "bin" / "lean"
        self.version = _run([self.lean, "--version"], cwd=cwd).stdout.strip()
        self.number = (re.search(r"version ([^,\s]+)", self.version) or [None, "unknown"])[1]
        if version and self.number != version:
            where = f"{self.project} uses" if self.project else "this machine has"
            raise LeanError(f"the bounty was locked with Lean {version}, but {where} Lean {self.number}")
        self.path = []
        if self.project:
            got = _run(["lake", "env", "printenv", "LEAN_PATH"], cwd=self.project)
            if got.returncode != 0:
                raise LeanError(f"`lake env` failed in {self.project}:\n{got.stdout.strip()}")
            self.path = [
                str((self.project / p).resolve())
                for p in got.stdout.strip().splitlines()[-1].split(":") if p
            ]

    def packages(self):
        """Exact versions of the project's dependencies, from lake-manifest.json."""
        if not self.project or not (self.project / "lake-manifest.json").exists():
            return []
        manifest = json.loads((self.project / "lake-manifest.json").read_text(encoding="utf-8"))
        keep = ("name", "scope", "type", "url", "rev", "inputRev", "inherited")
        return [{k: p[k] for k in keep if p.get(k) is not None} for p in manifest.get("packages", [])]

    def dependency_path(self):
        """`path` without the project's own modules, which a bounty file has no way to refer to."""
        if not self.project:
            return self.path
        manifest = self.project / "lake-manifest.json"
        folder = ".lake/packages"
        if manifest.exists():
            folder = json.loads(manifest.read_text(encoding="utf-8")).get("packagesDir") or folder
        packages = (self.project / folder).resolve()
        return [p for p in self.path if self.project not in Path(p).parents or packages in Path(p).parents]

    def engine(self) -> Path:
        """Compile the vetting engine for this toolchain, once."""
        key = hashlib.sha256(ENGINE.read_bytes() + self.version.encode()).hexdigest()[:16]
        base = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache").resolve()
        folder = base / "bountygate" / key
        if not (folder / "BountyGate.olean").exists():
            folder.mkdir(parents=True, exist_ok=True)
            # Another process or thread may be doing the same, so each one needs its own name.
            part = folder / f"part-{uuid.uuid4().hex}.olean"
            # Lean only compiles files under the directory it runs in.
            out = _run([self.lean, "-o", part, ENGINE.name], cwd=HERE, env={**os.environ, "LEAN_PATH": ""})
            if out.returncode != 0:
                raise LeanError(f"the vetting engine does not compile on {self.version}:\n{out.stdout[-3000:]}")
            part.rename(folder / "BountyGate.olean")
        return folder


def elan_env(version: str) -> dict:
    """The environment that makes `elan` pick this Lean, whatever the caller's own override says."""
    return {**os.environ, "ELAN_TOOLCHAIN": f"leanprover/lean4:v{version}"}


def sandbox(writable: Path, readable=(), memory=None):
    """The isolation that `lake comparator` uses: no network, no view of home or temporary
    directories, and no writes outside `writable`. Empty if bubblewrap is missing or cannot start."""
    if not shutil.which("bwrap"):
        return []
    # Files in the hidden folders are kept in memory. Older versions of bubblewrap cannot limit their size.
    if memory:
        size = str(int(memory * limits.GB / 4))
        limited = _sandbox(writable, readable, ["--size", size])
        if limited:
            return limited
    return _sandbox(writable, readable, [])


def _sandbox(writable, readable, size):
    hidden = ["/home", "/root", "/run", "/var", "/tmp", os.path.expanduser("~"), tempfile.gettempdir()]
    hidden = sorted({p for p in (Path(h).resolve() for h in hidden) if p.is_dir() and p != Path("/")})
    prefix = ["bwrap", "--ro-bind", "/", "/"]
    for p in hidden:
        prefix += [*size, "--tmpfs", str(p)]
    prefix += ["--dev", "/dev", "--proc", "/proc"]
    for p in readable:
        prefix += ["--ro-bind-try", str(p), str(p)]
    prefix += ["--bind", str(writable), str(writable), "--chdir", str(writable),
               "--unshare-all", "--die-with-parent", "--new-session"]
    ok = subprocess.run(prefix + ["true"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return prefix if ok.returncode == 0 else []


def read_report(path: Path):
    """Read the JSON that a sandboxed step wrote, or return None if there is none.

    Code in the sandbox can leave a trap instead: a link to a file that only we can read,
    a pipe that never says anything, or more data than fits in memory."""
    try:
        f = open(os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb")
    except FileNotFoundError:
        return None
    except OSError as e:
        raise LeanError(f"the report is not an ordinary file: {e.strerror}")
    with f:
        info = os.fstat(f.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_size > LARGEST_REPORT:
            raise LeanError("the report is not an ordinary file, or far too large")
        return json.loads(f.read(LARGEST_REPORT).decode("utf-8"))


def shorten(text: str, lines=100, width=500) -> str:
    """A submission decides what its own error messages say, and how much."""
    every = text.splitlines()
    out = [x if len(x) <= width else x[:width] + "…" for x in every[:lines]]
    return "\n".join(out + ([f"… and {len(every) - lines} more lines"] if len(every) > lines else []))


def hidden_characters(source: str) -> list[dict]:
    """Invisible characters can make the source look different to a reviewer than it does to Lean."""
    found = {}
    for number, line in enumerate(source.replace("\r\n", "\n").split("\n"), 1):
        for c in line:
            if c != "\t" and unicodedata.category(c) in ("Cc", "Cf", "Zl", "Zp"):
                found.setdefault(c, number)
    if not found:
        return []
    listed = [f"U+{ord(c):04X} {unicodedata.name(c, 'control character').lower()} (line {n})" for c, n in found.items()]
    return [{
        "code": "hidden-characters", "severity": "warning",
        "message": "the source contains characters that do not show: " + ", ".join(listed),
        "detail": "they can make text look different from what Lean reads, for example by reversing it, so remove them",
    }]


def runs_code(active) -> dict:
    return {
        "code": "runs-code", "severity": "warning",
        "message": f"the file uses {', '.join(f'`{x}`' for x in active)}, which can run code of its own",
        "detail": "such code can forge this report, or make the statement differ between here and the judge, so read the source",
    }


def vet(source: str, theorem: str | None = None, project=None, budget=BUDGET, timeout=3600,
        version=None, dependencies_only=False, memory=None) -> dict:
    """Run the engine on one theorem of a file and return its report, with a fingerprint added.

    With `dependencies_only`, the file may import what the project depends on but not the project."""
    if theorem:
        check_name(theorem)
    tc = Toolchain(project, version)
    return _examine(source, tc, f"#bounty_vet {CHALLENGE} {theorem or ''} {budget} {{out}}\n",
                    timeout, dependencies_only, memory)[0]


def vet_all(source: str, toolchain: Toolchain, budget=BUDGET, timeout=3600, memory=None, proved=False) -> list[dict]:
    """Vet every theorem in a file whose proof is `sorry`, and with `proved` the others too.

    A theorem that could not be vetted gets {"theorem": ..., "error": ...} instead of a report."""
    return _examine(source, toolchain, f"#bounty_vet_all {CHALLENGE} {budget} {{out}}{' proved' if proved else ''}\n",
                    timeout, False, memory)


def _examine(source, tc, request, timeout, dependencies_only, memory) -> list[dict]:
    engine = tc.engine()
    path = tc.dependency_path() if dependencies_only else tc.path
    with tempfile.TemporaryDirectory(prefix="bountygate-") as tmp:
        tmp = Path(tmp).resolve()
        # Each step writes to its own folder, so code in the file cannot plant anything for a later step.
        scan, build, report = tmp / "scan", tmp / "build", tmp / "report"
        # Lean files run code while they compile, so do not hand them this process's secrets.
        env = {k: os.environ[k] for k in ("PATH", "LANG", "LC_ALL", "LEAN_NUM_THREADS") if k in os.environ}

        def lean(folder, *args, also=()):
            box = sandbox(folder, [tc.prefix, engine, *path, *also], memory)
            # The engine comes first and the file last, so that the file cannot stand in for another module.
            lean_path = ":".join(map(str, [engine, *path, *also]))
            return _run([*box, tc.lean, *args], cwd=folder, env={**env, "HOME": str(folder), "LEAN_PATH": lean_path},
                        timeout=timeout, memory=memory)

        def command(folder, text):
            """Run one of the engine's commands and return the JSON that it writes, or its error."""
            driver, out_file = folder / "Driver.lean", folder / "out.json"
            driver.write_text(text.format(out=f'"{out_file}"'), encoding="utf-8")
            try:
                out = lean(folder, driver, also=() if folder == scan else (build,))
                error = re.sub(r"^vet:\d+:\d+: error: ", "", out.stdout.replace(str(driver), "vet").strip())
                error = error[-3000:] or f"Lean stopped with code {out.returncode} and wrote no report"
            except TimedOut as e:
                error = str(e)
            result = read_report(out_file)
            return (None, error) if result is None else (result, error)

        for folder in (scan, build, report):
            folder.mkdir()
            (folder / f"{CHALLENGE}.lean").write_text(source, encoding="utf-8")
        sandboxed = bool(sandbox(build, [tc.prefix]))
        with ThreadPoolExecutor(1) as aside:
            # This never runs the file, and nothing in the file can influence what it finds. In a sandbox, neither
            # can the steps below, so there is no need to wait for it. Without one, it has to come first.
            scanning = aside.submit(command, scan, f'import BountyGate\n#bounty_scan "{scan / CHALLENGE}.lean" {{out}}\n')
            if not sandboxed:
                scanning.exception()
            out = lean(build, "-o", build / f"{CHALLENGE}.olean", build / f"{CHALLENGE}.lean")
            if out.returncode != 0:
                text = out.stdout.replace(str(build / f"{CHALLENGE}.lean"), "file").strip()[-3000:]
                text = text or f"Lean stopped with code {out.returncode}"
                if dependencies_only and tc.project and "unknown module prefix" in text:
                    text += "\na bounty can import the project's dependencies, but not the project's own files"
                raise LeanError("the file does not compile:\n" + text)
            data, error = command(report, f"import {CHALLENGE}\nimport BountyGate\n{request}")
            active, scan_error = scanning.result()
        if active is None:
            raise LeanError("the file could not be read before compiling it:\n" + scan_error)
        if data is None:
            raise LeanError(error + (f"\n{runs_code(active)['message']}" if active else ""))
    reports = data if isinstance(data, list) else [data]
    for r in reports:
        if "canonical" not in r:
            r.setdefault("error", error)
            continue
        if active:
            r["findings"].append(runs_code(active))
        r["findings"] += hidden_characters(source)
        r["fingerprint"] = "sha256:" + hashlib.sha256(r.pop("canonical").encode()).hexdigest()
        r["environment"] = {"lean": tc.number, "packages": tc.packages()}
        r["sandboxed"] = sandboxed
    return reports


def check_packages(packages):
    """A bounty names its dependencies by git revision. Anything else cannot be rebuilt elsewhere."""
    for p in packages:
        if p.get("type") != "git":
            raise LeanError(f"dependency `{p['name']}` is a local path, so nobody else could rebuild this bounty")


def comparator_config(bounty: dict) -> dict:
    return {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": [bounty["theorem"]],
        "definition_names": [],
        "permitted_axioms": check_axioms(bounty["permitted_axioms"]),
    }


def write_judging_project(bounty: dict, solution: str, folder: Path, project=None):
    """Lay out the small Lake project that `lake comparator` judges."""
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "Challenge.lean").write_text(bounty["source"], encoding="utf-8")
    (folder / "Solution.lean").write_text(solution, encoding="utf-8")
    (folder / "lean-toolchain").write_text(f"leanprover/lean4:v{bounty['environment']['lean']}\n")
    (folder / "comparator.json").write_text(json.dumps(comparator_config(bounty), indent=2) + "\n", encoding="utf-8")
    lake = ['name = "bountycheck"', 'version = "0.1.0"', ""]
    packages = bounty["environment"]["packages"]
    check_packages(packages)
    for p in packages:
        if not p.get("inherited"):
            # A JSON string is also a TOML string.
            name, url, rev = (json.dumps(p[k], ensure_ascii=False) for k in ("name", "url", "rev"))
            lake += ["[[require]]", f"name = {name}", f"git = {url}", f"rev = {rev}", ""]
    for lib in ("Challenge", "Solution"):
        lake += ["[[lean_lib]]", f'name = "{lib}"', ""]
    (folder / "lakefile.toml").write_text("\n".join(lake), encoding="utf-8")
    if not packages:
        manifest = {"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [],
                    "name": "bountycheck", "lakeDir": ".lake"}
    else:
        if not project:
            raise LeanError("this bounty has dependencies: pass --project with a built copy of them")
        project = Path(project).resolve()
        manifest = json.loads((project / "lake-manifest.json").read_text(encoding="utf-8"))
        have = {p["name"]: p.get("rev") for p in manifest["packages"]}
        for p in packages:
            if have.get(p["name"]) != p.get("rev"):
                raise LeanError(f"`{p['name']}` in {project} is not the version this bounty was locked against")
        manifest["name"] = "bountycheck"
        for p in manifest["packages"]:
            if not p.get("inherited"):
                p["inputRev"] = p["rev"]
        # A real copy, not a link: the judged code may write to `.lake`.
        source = project / manifest.get("packagesDir", ".lake/packages")
        (folder / ".lake").mkdir(exist_ok=True)
        done = _run(["cp", "-a", "--reflink=auto", source, folder / ".lake" / "packages"], timeout=3600)
        if done.returncode != 0:
            raise LeanError(done.stdout)
        manifest["packagesDir"] = ".lake/packages"
    (folder / "lake-manifest.json").write_text(json.dumps(manifest, indent=1) + "\n")


STEPS = {
    "resolve_dependencies": "dependencies could not be resolved",
    "build_challenge": "the locked statement does not build",
    "build_solution": "the submission does not compile",
    "export_challenge": "the locked statement could not be exported",
    "export_solution": "the submission could not be exported",
    "compare_statements": "the submission proves a different statement",
    "check_axioms": "the submission uses an axiom that is not allowed",
    "kernel_reports": "the Lean kernel rejects the proof",
}


def _results(node) -> list[dict]:
    """A step has one result, or one for each checker that ran. Which steps have several depends on the Lean version."""
    parts = [node] if "judgement" in node else node.values()
    return [p for p in parts if isinstance(p, dict)]


def _flatten(node) -> str:
    if isinstance(node, str):
        return node
    if isinstance(node, dict):
        return "\n".join(filter(None, (_flatten(v) for k, v in node.items() if k != "judgement")))
    return ""


def compare(bounty: dict, solution: str, project=None, paranoid=False, no_sandbox=False, timeout=3600,
            memory=None) -> dict:
    """Judge a submission with Lean's own `lake comparator`."""
    check_judge(bounty["environment"]["lean"])
    with tempfile.TemporaryDirectory(prefix="bountygate-check-") as tmp:
        folder = Path(tmp) / "project"
        write_judging_project(bounty, solution, folder, project)
        cmd = ["lake", "comparator", "--json"]
        if paranoid:
            cmd.append("--paranoid")
        if no_sandbox:
            cmd.append("--inadvisably-no-sandbox")
        # The judge leaves its temporary files behind when it is stopped, so give it a place that goes away.
        spare = Path(tmp) / "tmp"
        spare.mkdir()
        env = {**elan_env(bounty["environment"]["lean"]), "TMPDIR": str(spare)}
        out = _run(cmd, cwd=folder, env=env, timeout=timeout, stderr=subprocess.PIPE, memory=memory)
    try:
        report = json.loads(out.stdout)
        if not isinstance(report, dict):
            raise ValueError
    except ValueError:
        text = (out.stderr.strip() + "\n" + out.stdout.strip()).strip()
        raise LeanError(text[-3000:] or f"lake comparator stopped with code {out.returncode} and no report")
    reasons = []
    for step, text in STEPS.items():
        node = report.get("report", {}).get(step)
        if not node:
            continue
        for part in _results(node):
            if part.get("judgement") == "failure":
                reasons.append({"step": step, "message": text, "detail": shorten(_flatten(part.get("output", {})).strip())})
    # Both signals have to agree, so stray output alone can never look like a pass.
    accepted = report.get("judgement") == "accepted" and out.returncode == 0
    if not accepted and not reasons:
        reasons.append({"step": "unknown", "message": "lake comparator did not accept the proof", "detail": out.stderr.strip()[-1000:]})
    return {
        "accepted": accepted,
        "sandboxed": bool(report.get("sandboxed")),
        "kernels": sorted(k for k, v in report.get("report", {}).get("kernel_reports", {}).items()
                          if v.get("judgement") == "success"),
        "reasons": reasons,
    }
