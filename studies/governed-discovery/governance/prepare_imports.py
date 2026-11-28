"""Build additional pinned library modules missing from the parent runtime."""
import argparse
import json
import os
import re
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--project", required=True, type=Path)
parser.add_argument("modules", nargs="*")
args = parser.parse_args()
project = args.project.resolve()
pins = json.loads((root / "dependencies/pins.json").read_text())
pkgs = [project / ".lake/packages" / pin["name"] for pin in pins[1:]]
paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True).strip()
env = dict(os.environ, LEAN_PATH=paths)
imports = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import(?:\s+all)?\s+([\w.]+)', re.M)
requested = args.modules or sorted({m for f in (root/"lean").glob("*.lean")
                                    for m in imports.findall(f.read_text()) if m.startswith("Mathlib.")})
finished = set()
def build(module):
    if module in finished:
        return
    finished.add(module)
    rel = Path(*module.split("."))
    for pkg in pkgs:
        source = pkg / rel.with_suffix(".lean")
        if not source.is_file():
            continue
        obj = pkg / ".lake/build/lib/lean" / rel.with_suffix(".olean")
        if obj.exists():
            return
        for dep in imports.findall(source.read_text()):
            build(dep)
        print("Compiling pinned source", module, flush=True)
        obj.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["lean", "-o", str(obj), str(source.relative_to(pkg))],
                       cwd=pkg, env=env, check=True)
        return
for mod in requested:
    build(mod)
