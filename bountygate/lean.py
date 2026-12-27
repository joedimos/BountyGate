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


class LeanError(Exception):
    """Lean could not be run, or rejected the file."""


def _run(cmd, cwd=None, env=None, timeout=900):
    try:
        return subprocess.run(
            [str(c) for c in cmd], cwd=cwd, env=env, timeout=timeout,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace",
        )
    except FileNotFoundError:
        raise LeanError(f"`{cmd[0]}` was not found. Install Lean from https://lean-lang.org/install/")
    except subprocess.TimeoutExpired:
        raise LeanError(f"Lean did not finish within {timeout} seconds")


class Toolchain:
    """The Lean that a project uses, or the default one if there is no project."""

    def __init__(self, project: Path | None = None):
        self.project = Path(project).resolve() if project else None
        cwd = self.project or Path.cwd()
        out = _run(["lean", "--print-prefix"], cwd=cwd)
        if out.returncode != 0:
            raise LeanError(out.stdout.strip())
        self.lean = Path(out.stdout.strip().splitlines()[-1]) / "bin" / "lean"
        self.version = _run([self.lean, "--version"], cwd=cwd).stdout.strip()
        self.number = (re.search(r"version ([^,\s]+)", self.version) or [None, "unknown"])[1]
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
        manifest = json.loads((self.project / "lake-manifest.json").read_text())
        keep = ("name", "scope", "type", "url", "rev", "inputRev", "inherited")
        return [{k: p[k] for k in keep if p.get(k) is not None} for p in manifest.get("packages", [])]

    def engine(self) -> Path:
        """Compile the vetting engine for this toolchain, once."""
        key = hashlib.sha256(ENGINE.read_bytes() + self.version.encode()).hexdigest()[:16]
        base = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache"))
        folder = base / "bountygate" / key
        if not (folder / "BountyGate.olean").exists():
            folder.mkdir(parents=True, exist_ok=True)
            part = folder / f"part-{os.getpid()}.olean"
            out = _run([self.lean, "-o", part, ENGINE], env={**os.environ, "LEAN_PATH": ""})
            if out.returncode != 0:
                raise LeanError(f"the vetting engine does not compile on {self.version}:\n{out.stdout[-3000:]}")
            part.rename(folder / "BountyGate.olean")
        return folder


def sandbox(writable: Path):
    """No network, and no writes outside `writable`, when bubblewrap is available."""
    if not shutil.which("bwrap"):
        return []
    prefix = ["bwrap", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc",
              "--bind", str(writable), str(writable), "--unshare-all", "--die-with-parent"]
    ok = subprocess.run(prefix + ["true"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return prefix if ok.returncode == 0 else []


def guess_theorem(source: str) -> str:
    """The only theorem in the file whose proof is `sorry`; otherwise the caller must name one."""
    clean = re.sub(r"/-.*?-/", " ", source, flags=re.S)
    clean = re.sub(r"--[^\n]*", " ", clean)
    if re.search(r"^\s*namespace\s", clean, flags=re.M):
        raise LeanError("the file uses a namespace, so give the theorem's full name")
    names = [n for n in re.findall(r"^\s*(?:theorem|lemma)\s+([^\s:({\[]+)", clean, flags=re.M)
             if not n.endswith(".witness")]
    if len(names) != 1:
        found = ", ".join(names) or "none"
        raise LeanError(f"name the theorem to vet (found: {found})")
    return names[0]


def vet(source: str, theorem: str | None, project=None, budget=20000, timeout=900) -> dict:
    """Run the engine on a source file and return its report, with a fingerprint added."""
    tc = Toolchain(project)
    theorem = theorem or guess_theorem(source)
    engine = tc.engine()
    with tempfile.TemporaryDirectory(prefix="bountygate-") as tmp:
        tmp = Path(tmp)
        box = sandbox(tmp)
        env = {**os.environ, "LEAN_PATH": ":".join([str(tmp), str(engine), *tc.path])}
        problem = tmp / f"{CHALLENGE}.lean"
        problem.write_text(source)
        out = _run([*box, tc.lean, "-o", tmp / f"{CHALLENGE}.olean", problem], cwd=tmp, env=env, timeout=timeout)
        if out.returncode != 0:
            raise LeanError("the file does not compile:\n" + out.stdout.replace(str(problem), "file").strip()[-3000:])
        driver = tmp / "Driver.lean"
        report = tmp / "report.json"
        driver.write_text(
            f"import {CHALLENGE}\nimport BountyGate\n"
            f'#bounty_vet {CHALLENGE} {theorem} {budget} "{report}"\n'
        )
        out = _run([*box, tc.lean, driver], cwd=tmp, env=env, timeout=timeout)
        if not report.exists():
            text = out.stdout.replace(str(driver), "vet").strip()
            raise LeanError(re.sub(r"^vet:\d+:\d+: error: ", "", text)[-3000:])
        data = json.loads(report.read_text())
    canonical = data.pop("canonical")
    data["fingerprint"] = "sha256:" + hashlib.sha256(canonical.encode()).hexdigest()
    data["environment"] = {"lean": tc.number, "packages": tc.packages()}
    data["sandboxed"] = bool(box)
    return data


def comparator_config(bounty: dict) -> dict:
    return {
        "challenge_module": "Challenge",
        "solution_module": "Solution",
        "theorem_names": [bounty["theorem"]],
        "definition_names": [],
        "permitted_axioms": bounty["permitted_axioms"],
    }


def write_judging_project(bounty: dict, solution: str, folder: Path, project=None):
    """Lay out the small Lake project that `lake comparator` judges."""
    folder.mkdir(parents=True, exist_ok=True)
    (folder / "Challenge.lean").write_text(bounty["source"])
    (folder / "Solution.lean").write_text(solution)
    (folder / "lean-toolchain").write_text(f"leanprover/lean4:v{bounty['environment']['lean']}\n")
    (folder / "comparator.json").write_text(json.dumps(comparator_config(bounty), indent=2) + "\n")
    lake = ['name = "bountycheck"', 'version = "0.1.0"', ""]
    packages = bounty["environment"]["packages"]
    for p in packages:
        if p.get("inherited"):
            continue
        if p.get("type") != "git":
            raise LeanError(f"dependency `{p['name']}` is a local path, so nobody else could rebuild this bounty")
        lake += ["[[require]]", f'name = "{p["name"]}"', f'git = "{p["url"]}"', f'rev = "{p["rev"]}"', ""]
    for lib in ("Challenge", "Solution"):
        lake += ["[[lean_lib]]", f'name = "{lib}"', ""]
    (folder / "lakefile.toml").write_text("\n".join(lake))
    if not packages:
        manifest = {"version": "1.1.0", "packagesDir": ".lake/packages", "packages": [],
                    "name": "bountycheck", "lakeDir": ".lake"}
    else:
        if not project:
            raise LeanError("this bounty has dependencies: pass --project with a built copy of them")
        project = Path(project).resolve()
        manifest = json.loads((project / "lake-manifest.json").read_text())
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


def _flatten(node) -> str:
    if isinstance(node, str):
        return node
    if isinstance(node, dict):
        return "\n".join(filter(None, (_flatten(v) for k, v in node.items() if k != "judgement")))
    return ""


def compare(bounty: dict, solution: str, project=None, paranoid=False, no_sandbox=False, timeout=3600) -> dict:
    """Judge a submission with Lean's own `lake comparator`."""
    with tempfile.TemporaryDirectory(prefix="bountygate-check-") as tmp:
        folder = Path(tmp) / "project"
        write_judging_project(bounty, solution, folder, project)
        cmd = ["lake", "comparator", "--json"]
        if paranoid:
            cmd.append("--paranoid")
        if no_sandbox:
            cmd.append("--inadvisably-no-sandbox")
        out = _run(cmd, cwd=folder, timeout=timeout)
    start = out.stdout.find("{")
    try:
        report, _ = json.JSONDecoder().raw_decode(out.stdout[start:])
    except ValueError:
        raise LeanError(out.stdout.strip()[-3000:] or "lake comparator produced no report")
    reasons = []
    for step, text in STEPS.items():
        node = report.get("report", {}).get(step)
        if not node:
            continue
        parts = node.values() if step == "kernel_reports" else [node]
        for part in parts:
            if isinstance(part, dict) and part.get("judgement") == "failure":
                reasons.append({"step": step, "message": text, "detail": _flatten(part.get("output", {})).strip()})
    # Both signals have to agree, so stray output alone can never look like a pass.
    accepted = report.get("judgement") == "accepted" and out.returncode == 0
    if not accepted and not reasons:
        reasons.append({"step": "unknown", "message": "lake comparator did not accept the proof", "detail": out.stdout.strip()[-1000:]})
    return {
        "accepted": accepted,
        "sandboxed": bool(report.get("sandboxed")),
        "kernels": sorted(report.get("report", {}).get("kernel_reports", {})),
        "reasons": reasons,
    }
