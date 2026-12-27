"""Everything that talks to a Lean installation."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ENGINE = HERE / "BountyGate.lean"
CHALLENGE = "BountyChallenge"
STANDARD_AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
# The first version whose `lake comparator` can print the JSON report that `compare` reads.
FIRST_JUDGE = (4, 37)


class LeanError(Exception):
    """Lean could not be run, or rejected the file."""


def _run(cmd, cwd=None, env=None, timeout=900, stderr=subprocess.STDOUT):
    try:
        return subprocess.run(
            [str(c) for c in cmd], cwd=cwd, env=env, timeout=timeout, stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE, stderr=stderr, encoding="utf-8", errors="replace",
        )
    except FileNotFoundError:
        raise LeanError(f"`{cmd[0]}` was not found. Install Lean from https://lean-lang.org/install/")
    except subprocess.TimeoutExpired:
        raise LeanError(f"Lean did not finish within {timeout} seconds")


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
            part = folder / f"part-{os.getpid()}.olean"
            # Lean only compiles files under the directory it runs in.
            out = _run([self.lean, "-o", part, ENGINE.name], cwd=HERE, env={**os.environ, "LEAN_PATH": ""})
            if out.returncode != 0:
                raise LeanError(f"the vetting engine does not compile on {self.version}:\n{out.stdout[-3000:]}")
            part.rename(folder / "BountyGate.olean")
        return folder


def elan_env(version: str) -> dict:
    """The environment that makes `elan` pick this Lean, whatever the caller's own override says."""
    return {**os.environ, "ELAN_TOOLCHAIN": f"leanprover/lean4:v{version}"}


def sandbox(writable: Path, readable=()):
    """The isolation that `lake comparator` uses: no network, no view of home or temporary
    directories, and no writes outside `writable`. Empty if bubblewrap is missing or cannot start."""
    if not shutil.which("bwrap"):
        return []
    hidden = ["/home", "/root", "/run", "/var", "/tmp", os.path.expanduser("~"), tempfile.gettempdir()]
    hidden = sorted({p for p in (Path(h).resolve() for h in hidden) if p.is_dir() and p != Path("/")})
    prefix = ["bwrap", "--ro-bind", "/", "/"]
    for p in hidden:
        prefix += ["--tmpfs", str(p)]
    prefix += ["--dev", "/dev", "--proc", "/proc"]
    for p in readable:
        prefix += ["--ro-bind-try", str(p), str(p)]
    prefix += ["--bind", str(writable), str(writable), "--chdir", str(writable),
               "--unshare-all", "--die-with-parent", "--new-session"]
    ok = subprocess.run(prefix + ["true"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return prefix if ok.returncode == 0 else []


def vet(source: str, theorem: str | None = None, project=None, budget=20000, timeout=3600,
        version=None, dependencies_only=False) -> dict:
    """Run the engine on a source file and return its report, with a fingerprint added.

    With `dependencies_only`, the file may import what the project depends on but not the project."""
    if theorem:
        check_name(theorem)
    tc = Toolchain(project, version)
    engine = tc.engine()
    path = tc.dependency_path() if dependencies_only else tc.path
    with tempfile.TemporaryDirectory(prefix="bountygate-") as tmp:
        tmp = Path(tmp).resolve()
        box = sandbox(tmp, [tc.prefix, engine, *path])
        # Lean files run code while they compile, so do not hand them this process's secrets.
        env = {k: os.environ[k] for k in ("PATH", "LANG", "LC_ALL", "LEAN_NUM_THREADS") if k in os.environ}
        env.update(HOME=str(tmp), LEAN_PATH=":".join([str(tmp), str(engine), *path]))
        problem = tmp / f"{CHALLENGE}.lean"
        problem.write_text(source, encoding="utf-8")
        out = _run([*box, tc.lean, "-o", tmp / f"{CHALLENGE}.olean", problem], cwd=tmp, env=env, timeout=timeout)
        if out.returncode != 0:
            text = out.stdout.replace(str(problem), "file").strip()[-3000:] or f"Lean stopped with code {out.returncode}"
            if dependencies_only and project and "unknown module prefix" in text:
                text += "\na bounty can import the project's dependencies, but not the project's own files"
            raise LeanError("the file does not compile:\n" + text)
        driver = tmp / "Driver.lean"
        report = tmp / "report.json"
        driver.write_text(
            f"import {CHALLENGE}\nimport BountyGate\n"
            f'#bounty_vet {CHALLENGE} {theorem or ""} {budget} "{report}"\n', encoding="utf-8"
        )
        out = _run([*box, tc.lean, driver], cwd=tmp, env=env, timeout=timeout)
        if not report.exists():
            text = re.sub(r"^vet:\d+:\d+: error: ", "", out.stdout.replace(str(driver), "vet").strip())
            raise LeanError(text[-3000:] or f"Lean stopped with code {out.returncode}")
        data = json.loads(report.read_text(encoding="utf-8"))
    canonical = data.pop("canonical")
    data["fingerprint"] = "sha256:" + hashlib.sha256(canonical.encode()).hexdigest()
    data["environment"] = {"lean": tc.number, "packages": tc.packages()}
    data["sandboxed"] = bool(box)
    return data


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


def compare(bounty: dict, solution: str, project=None, paranoid=False, no_sandbox=False, timeout=3600) -> dict:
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
        out = _run(cmd, cwd=folder, env=elan_env(bounty["environment"]["lean"]), timeout=timeout, stderr=subprocess.PIPE)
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
                reasons.append({"step": step, "message": text, "detail": _flatten(part.get("output", {})).strip()})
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
