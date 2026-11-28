"""Compile missing Mathlib imports from the pinned local Git tree, using a separate object path."""
import argparse
import os
from pathlib import Path
import re
import subprocess


def prepare(project, overlay, modules):
    raw = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=project,text=True).strip()
    libs = [(project/p).resolve() for p in raw.split(os.pathsep)]
    root = project/".lake/packages/mathlib"
    # Lean resolves a top-level module prefix in one library directory.
    # Combine pinned cache objects with newly built objects in the same tree.
    cached = root/".lake/build/lib/lean/Mathlib"
    overlay.mkdir(parents=True,exist_ok=True)
    for parent, _, files in os.walk(cached):
        target = overlay/"Mathlib"/Path(parent).relative_to(cached)
        target.mkdir(parents=True,exist_ok=True)
        for name in files:
            link = target/name
            if not link.exists():
                link.symlink_to(Path(parent)/name)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[overlay,*libs])))
    seen = set()
    built = []
    def visit(module):
        if module in seen or not module.startswith("Mathlib."):
            return
        seen.add(module)
        path = Path(*module.split("."))
        obj = path.with_suffix(".olean")
        if any((lib/obj).exists() for lib in [overlay,*libs]):
            return
        source = path.with_suffix(".lean")
        for dep in re.findall(r"^(?:(?:public|meta|private)\s+)*import\s+([\w.]+)",(root/source).read_text(),re.M):
            visit(dep)
        (overlay/obj).parent.mkdir(parents=True,exist_ok=True)
        subprocess.run(["lean","-o",str(overlay/obj),str(source)],cwd=root,env=env,check=True)
        built.append(module)
    for m in modules:
        visit(m)
    return built


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project",required=True,type=Path)
    parser.add_argument("--overlay",required=True,type=Path)
    parser.add_argument("modules",nargs="+")
    args=parser.parse_args()
    for module in prepare(args.project.resolve(),args.overlay.resolve(),args.modules):
        print(module)
