"""Compile every proof, inspect transitive axioms, then replay each compiled module."""
import argparse
import datetime
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SOURCES = ROOT / "lean"


def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")


def run(args, *, cwd, env, output=False):
    print("$", " ".join(map(str, args)), flush=True)
    v = subprocess.run(args, cwd=cwd, env=env, check=True, text=True,
                       stdout=subprocess.PIPE if output else None)
    return v.stdout.strip() if output else None


def sources():
    files={f.stem: f for f in SOURCES.glob("*.lean")}
    imports={n: re.findall(r"^import\s+([.\w]+)", f.read_text(), re.MULTILINE)
             for n,f in files.items()}
    ordering=[]
    def visit(n, ancestors):
        if n in ordering:
            return
        if n in ancestors:
            raise ValueError("Cyclic import: "+n)
        for dep in imports[n]:
            if dep in files:
                visit(dep, ancestors | {n})
        ordering.append(n)
    for n in sorted(files):
        visit(n,set())
    mathlib=sorted({i for deps in imports.values() for i in deps if i.startswith("Mathlib.")})
    return files,ordering,mathlib


def write_audit(destination, modules):
    quoted=", ".join('"' + m + '"' for m in modules)
    body = '''
open Lean Elab Command in
run_cmd do
  let modules : List String := [MODULE_LIST]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut checked := 0
  let mut results : Array String := #[]
  let mut seen : Array String := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !modules.contains owner.toString then continue
    match info with
    | .axiomInfo _ => throwError "custom axiom {name} in {owner}"
    | .thmInfo _ =>
      let axioms ← Lean.collectAxioms name
      for ax in axioms do
        unless allowed.contains ax do
          throwError "forbidden axiom {ax} in {owner}.{name}"
      unless seen.contains owner.toString do
        seen := seen.push owner.toString
      results := results.push s!"{owner} | {name} | {axioms}"
      checked := checked + 1
    | _ => pure ()
  for owner in modules do
    unless seen.contains owner do throwError "no theorem audited for {owner}"
  for row in results.qsort (fun a b => a < b) do
    IO.println row
  IO.println s!"Transitive axiom allowlist passed for {checked} project theorems."
'''
    destination.write_text("import Lean\n"+"".join("import "+m+"\n" for m in modules)+
                           body.replace("MODULE_LIST",quoted))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--project",type=Path,required=True,help="Pinned formal-conjectures checkout")
    p.add_argument("--build-dependencies",action="store_true",help="Build the imported Mathlib modules from source first")
    args=p.parse_args()
    env=os.environ.copy()
    files,modules,external=sources()
    print(stamp(), flush=True)
    version=run(["lean","--version"],cwd=ROOT,env=env,output=True)
    print(version,flush=True)
    if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("Unexpected Lean toolchain")
    expected = {name: hashlib.sha256(path.read_bytes()).hexdigest() for name, path in files.items()}
    for name, path in files.items():
        forbidden = re.search(r"\b(sorry|admit|axiom|native_decide)\b", path.read_text())
        if forbidden:
            raise ValueError(f"Unexpected token {forbidden.group()} in {name}")
    print(f"Source scan passed for {len(files)} investigation modules.", flush=True)
    project = args.project.resolve()
    for pin in json.loads((ROOT / "dependencies" / "pins.json").read_text()):
        checkout = (project if pin["name"] == "formal-conjectures"
                    else project / ".lake" / "packages" / pin["name"])
        head = run(["git", "rev-parse", "HEAD"], cwd=checkout, env=env, output=True)
        if head != pin["commit"]:
            raise ValueError(f"Wrong revision for {pin['name']}: {head}")
        print(pin["name"], head, flush=True)
    if args.build_dependencies:
        run(["lake","build",*external],cwd=project,env=env)
    paths=run(["lake","env","printenv","LEAN_PATH"],cwd=project,env=env,output=True)
    paths=os.pathsep.join(str((project/part).resolve()) for part in paths.split(os.pathsep))
    with tempfile.TemporaryDirectory(prefix="generalized-parity-") as tmp:
        build=Path(tmp)
        env["LEAN_PATH"]=str(build)+os.pathsep+paths
        for m in modules:
            print(expected[m], files[m].name, flush=True)
            run(["lean","-DwarningAsError=true","-o",build/(m+".olean"),files[m].name],
                cwd=SOURCES,env=env)
        audit=build/"AuditAll.lean"
        write_audit(audit, modules)
        run(["lean","-DwarningAsError=true",audit.name],cwd=build,env=env)
        for m in modules:
            run(["leanchecker","-v",m],cwd=SOURCES,env=env)
    current = {f.stem: hashlib.sha256(f.read_bytes()).hexdigest() for f in SOURCES.glob("*.lean")}
    if expected != current:
        raise ValueError("Investigation sources changed during verification")
    print(f"{stamp()} | PASS | {len(modules)} modules independently replayed",flush=True)


if __name__ == "__main__":
    main()
