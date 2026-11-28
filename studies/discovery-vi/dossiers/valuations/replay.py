"""Build and kernel-replay the dyadic A186997 truncation proofs and their pinned source dependencies."""
import argparse
from datetime import datetime, timezone
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

arguments = argparse.ArgumentParser(description=__doc__)
arguments.add_argument("--upstream-lean", required=True, type=Path)
arguments.add_argument("--ballot-lean", required=True, type=Path)
arguments.add_argument("--project", required=True, type=Path)
arguments.add_argument("--bin", required=True, type=Path)
args = arguments.parse_args()
home = Path(__file__).resolve().parent
project = args.project.resolve()
bins = args.bin.resolve()
baseline = args.upstream_lean.resolve()
ballot = args.ballot_lean.resolve()
root = home/"lean"
required = ["HannaCoefficientValuation", "A186997Arithmetic", "A186997Dominance",
            "A186997Series", "A186997Ballot", "A186997TailOrders", "A186997DyadicPivot",
            "A186997DyadicResolution"]
def utc():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")

def run(command, cwd, env, capture=False):
    print("$", " ".join(map(str, command)), flush=True)
    result = subprocess.run(command, cwd=cwd, env=env, check=True, text=True,
                            stdout=subprocess.PIPE if capture else None)
    return result.stdout.strip() if capture else None

env = dict(os.environ, PATH=str(bins)+os.pathsep+os.environ["PATH"])
print(utc(), flush=True)
version = run(["lean","--version"], project, env, True)
print(version, flush=True)
assert "version 4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
for folder, revision in ((project,"9097e2f90e66d2f6244209cb1c07f7120d17ec53"),
                         (project/".lake/packages/mathlib","0df444a360eaa60ab8c11dca51a86af692955474")):
    assert run(["git","rev-parse","HEAD"], folder, env, True)==revision
    print(folder.name, revision, flush=True)
paths = run(["lake","env","printenv","LEAN_PATH"], project, env, True)
with tempfile.TemporaryDirectory(prefix="a186997-dyadic-") as temp:
    out = Path(temp)
    env["LEAN_PATH"] = temp+os.pathsep+paths
    for name in required:
        src=next(p/(name+".lean") for p in (root,ballot,baseline) if (p/(name+".lean")).is_file())
        code=src.read_text()
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b",code),name
        print(hashlib.sha256(src.read_bytes()).hexdigest(),src.name,flush=True)
        run(["lean","-j1","-DwarningAsError=true","-o",out/(name+".olean"),src.name],src.parent,env)
    audit = out/"DyadicAudit.lean"
    module_list = ",".join('"'+name+'"' for name in required)
    audit.write_text("import Lean\n"+"".join("import "+name+"\n" for name in required)+'''
open Lean Elab Command in
run_cmd do
  let owners : List String := ['''+module_list+''']
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen := #[]
  let mut count := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!.toString
    unless owners.contains owner do continue
    match info with
    | .axiomInfo _ => throwError "custom axiom {name} in {owner}"
    | .thmInfo _ =>
      let ax ← Lean.collectAxioms name
      for x in ax do
        unless allowed.contains x do throwError "forbidden axiom {x} in {name}"
      unless seen.contains owner do seen := seen.push owner
      count := count + 1
    | _ => pure ()
  for owner in owners do
    unless seen.contains owner do throwError "uncovered {owner}"
  IO.println s!"All {count} theorem declarations passed the transitive axiom audit in {seen.size} modules."
''')
    run(["lean","-j1","-DwarningAsError=true",audit.name],out,env)
    for name in required:
        run(["leanchecker","-v",name],out,env)
print(utc(),"| PASS | all 8 modules independently kernel-replayed",flush=True)
