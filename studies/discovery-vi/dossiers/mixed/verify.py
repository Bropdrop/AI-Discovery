"""Rebuild the mixed-support modules, audit their theorems and replay their kernels."""

import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
MODULES = ("MixedCRT", "BoundedDFAComparison", "FiniteExceptionDFA",
           "ReachableStateBound", "CanonicalMixedDecision")


def run(*command, cwd, env):
    print("+", " ".join(map(str, command)), flush=True)
    subprocess.run(command, cwd=cwd, env=env, check=True)


def main():
    env = os.environ.copy()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise RuntimeError("Unexpected Lean version")
    dependencies = env.get("LEAN_PATH", "").split(os.pathsep)
    dependencies = [str(Path(d).resolve()) for d in dependencies if d]
    with tempfile.TemporaryDirectory(prefix="mixed-crt-") as temporary:
        build = Path(temporary)
        env["LEAN_PATH"] = os.pathsep.join([str(build), *dependencies])
        for module in MODULES:
            source = ROOT / "lean" / f"{module}.lean"
            data = source.read_bytes()
            if re.search(rb"\b(sorry|admit|axiom|native_decide)\b", data):
                raise ValueError(f"Unexpected proof token in {module}")
            print(hashlib.sha256(data).hexdigest(), source.name, flush=True)
            run("lean", "-DwarningAsError=true", "-o", build / f"{module}.olean", source.name,
                cwd=source.parent, env=env)
        for source in ("Audit.lean", "Smoke.lean"):
            run("lean", "-DwarningAsError=true", source, cwd=ROOT / "verification", env=env)
        for module in MODULES:
            run("leanchecker", "-v", module, cwd=build, env=env)
    print("PASS. Rebuilt, axiom-audited and kernel-replayed all five modules.", flush=True)


if __name__ == "__main__":
    main()
