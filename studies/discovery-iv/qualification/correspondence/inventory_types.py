"""Export type, direct project references and audited axioms from a rebuilt anonymous source checkout."""
import argparse,contextlib,importlib.util,json,os,subprocess,tempfile
from pathlib import Path

p=argparse.ArgumentParser()
p.add_argument('--checkout',type=Path,required=True)
p.add_argument('--project',type=Path,required=True)
p.add_argument('--lean-bin',type=Path,required=True)
p.add_argument('--output',type=Path,required=True)
p.add_argument('--build',type=Path,help='Retain build for inspecting failed runs')
a=p.parse_args(); root=a.checkout.resolve()/'studies/governed-discovery'
spec=importlib.util.spec_from_file_location("baseline_verify",root/'verify.py')
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
environment=dict(os.environ, PATH=str(a.lean_bin.resolve())+os.pathsep+os.environ['PATH'])
version=subprocess.check_output(['lean','--version'],env=environment,text=True).strip();print(version,flush=True)
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
project=a.project.resolve()
for pin in json.loads((root/'dependencies/pins.json').read_text()):
 repo=project if pin['name']=='formal-conjectures' else project/'.lake/packages'/pin['name']
 assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip()==pin['commit'],pin['name']
search=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],env=environment,cwd=project,text=True).strip()
deps=os.pathsep.join(str((project/x).resolve()) for x in search.split(os.pathsep))
files,mods,external=v.sources()
with (contextlib.nullcontext(a.build.resolve()) if a.build else tempfile.TemporaryDirectory(prefix='iv-types-')) as tmp:
 target=Path(tmp);target.mkdir(exist_ok=True);env=dict(environment,LEAN_PATH=str(target)+os.pathsep+deps)
 for m in mods:
  if a.build and (target/(m+'.olean')).is_file(): continue
  print('Compiling',m,flush=True)
  subprocess.run(['lean','-DwarningAsError=true','-o',str(target/(m+'.olean')),files[m].name],cwd=files[m].parent,env=env,check=True)
 cmd='''
open Lean Elab Command Meta in
run_cmd do
  let mods : List String := [MODULES]
  let env ← getEnv
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx.toNat]!.toString
    if !mods.contains owner then continue
    let .thmInfo t := info | continue
    let ty ← liftTermElabM do Meta.ppExpr t.type
    let axioms ← Lean.collectAxioms n
    let mut deps := #[]
    for c in info.getUsedConstantsAsSet.toList do
      let some i := env.getModuleIdxFor? c | continue
      if mods.contains env.header.moduleNames[i.toNat]!.toString then deps := deps.push c.toString
    let j := Json.mkObj [("module",toJson owner),("name",toJson n.toString),("type",toJson ty.pretty),("axioms",toJson (axioms.map Name.toString)),("direct_project_dependencies",toJson deps)]
    IO.println j.compress
'''.replace('MODULES',','.join(json.dumps(m) for m in mods))
 f=target/'Export.lean';f.write_text(''.join('import '+m+'\n' for m in mods)+'import Lean\n'+cmd)
 subprocess.run(['lean','-DwarningAsError=true',f.name],cwd=target,env=env,check=True,stdout=a.output.open('w'))
print('OK',len(a.output.read_text().splitlines()),flush=True)
