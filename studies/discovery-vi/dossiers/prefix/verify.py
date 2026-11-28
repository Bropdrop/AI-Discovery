"""Recompile the three prefix modules against their qualified Discovery VI dependencies."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
MODULES = (ROOT / "lean" / "PrescribedSupportPrefix.lean",
           ROOT / "optional" / "FiniteSourceCutoff.lean",
           ROOT / "optional" / "PurePrefix.lean")


def run(*cmd, cwd, env):
    print("+", " ".join(map(str, cmd)), flush=True)
    subprocess.run(cmd, cwd=cwd, env=env, check=True)


def main():
    version = subprocess.check_output(["lean","--version"], text=True).strip()
    print(version, flush=True)
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("Unexpected Lean version")
    env = os.environ.copy()
    deps = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix="prescribed-prefix-") as tmp:
        build = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join([str(build), *deps])
        for path in MODULES:
            data = path.read_bytes()
            if re.search(rb"\b(sorry|admit|axiom|native_decide)\b",data):
                raise ValueError(f"Forbidden token in {path.name}")
            print(hashlib.sha256(data).hexdigest(), path.name, flush=True)
            run("lean","-DwarningAsError=true","-o",build / (path.stem+".olean"),path.name,
                cwd=path.parent,env=env)
        run("lean","-DwarningAsError=true","Audit.lean",cwd=ROOT/"verification",env=env)
        for path in MODULES:
            run("leanchecker","-v",path.stem,cwd=build,env=env)
    print("PASS. Recompiled three modules, audited all theorems and replayed all kernels.", flush=True)


if __name__ == "__main__":
    main()
