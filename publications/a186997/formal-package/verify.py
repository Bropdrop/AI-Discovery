"""Replay the A186997 proof from fresh project objects using the locked Mathlib checkout."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

PACKAGE = Path(__file__).resolve().parent
SOURCES = PACKAGE / "lean"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def capture(command, directory):
    return subprocess.check_output(command, cwd=directory, text=True).strip()


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def project_order():
    files = {p.stem: p for p in SOURCES.glob("*.lean")}
    order = []
    visiting = set()

    def visit(module):
        if module in order:
            return
        if module in visiting:
            raise ValueError(f"Import cycle at {module}")
        visiting.add(module)
        for dep in re.findall(r"^import ([\w.]+)", files[module].read_text(), re.MULTILINE):
            if dep in files:
                visit(dep)
        visiting.remove(module)
        order.append(module)

    visit("A186997")
    if set(order) != set(files):
        raise ValueError("Unexpected source outside the theorem's dependency closure")
    return order


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dependencies", type=Path, default=PACKAGE,
                        help="Lake project with the locked Mathlib and its built dependencies")
    options = parser.parse_args()
    project = options.dependencies.resolve()
    print(datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"), flush=True)
    version = capture(["lean", "--version"], PACKAGE)
    if "version 4.33.1," not in version or COMPILER not in version:
        raise ValueError(f"Unexpected Lean toolchain: {version}")
    print(version, flush=True)
    for line in (PACKAGE / "upstream-sources.sha256").read_text().splitlines():
        expected, name = line.split()
        if sha256(PACKAGE / name) != expected:
            raise ValueError(f"Upstream source digest mismatch at {name}")
    manifest = json.loads((PACKAGE / "lake-manifest.json").read_text())
    package_dir = project / manifest["packagesDir"]
    for dep in manifest["packages"]:
        head = capture(["git", "rev-parse", "HEAD"], package_dir / dep["name"])
        if head != dep["rev"]:
            raise ValueError(f"Unexpected revision of {dep['name']}: {head}")
        print(f"Dependency {dep['name']} {head}", flush=True)
    lake_paths = capture(["lake", "env", "printenv", "LEAN_PATH"], project).split(os.pathsep)
    paths = [str((project / value).resolve()) for value in lake_paths]
    modules = project_order()
    with tempfile.TemporaryDirectory(prefix="a186997-proof-") as temp:
        build = Path(temp)
        env = os.environ | {"LEAN_PATH": os.pathsep.join([str(build), *paths])}
        for module in modules:
            source = SOURCES / (module + ".lean")
            print(f"Compile {module} {sha256(source)}", flush=True)
            subprocess.run(["lean", "-DwarningAsError=true", "-o", build / (module + ".olean"),
                            source.name], cwd=SOURCES, env=env, check=True)
        subprocess.run(["lean", "-DwarningAsError=true", "Audit.lean"],
                       cwd=PACKAGE / "verification", env=env, check=True)
        for module in modules:
            print(f"Replay leanchecker -v {module}", flush=True)
            subprocess.run(["leanchecker", "-v", module], cwd=SOURCES, env=env, check=True)
    print(f"PASS. Built and independently replayed {len(modules)} project modules.", flush=True)


if __name__ == "__main__":
    main()
