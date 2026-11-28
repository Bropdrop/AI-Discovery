"""Recheck the worked example's exact theorem and print its standard gate transcript."""
from pathlib import Path
import argparse,hashlib,os,subprocess,tempfile
p=argparse.ArgumentParser();p.add_argument('--project',type=Path,required=True);p.add_argument('--lean-bin',type=Path,required=True);p.add_argument('--theory',type=Path,required=True,help='Directory containing the pinned PolynomialMapCertificate.olean and its dependencies');a=p.parse_args()
here=Path(__file__).resolve().parent;source=here/'evidence'/'BlindUnivariate.lean';name='GovernedDiscovery.HeldOutPolynomialCertificates.A826340_map0_shifted_3_mod_8'
env=dict(os.environ,PATH=str(a.lean_bin.resolve())+os.pathsep+os.environ['PATH'])
def run(cmd,cwd,env):
 return subprocess.run(cmd,env=env,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,check=True).stdout
v=run(['lean','--version'],a.project,env).strip();print(v);assert '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in v
pp=run(['lake','env','printenv','LEAN_PATH'],a.project,env).strip()
deps=os.pathsep.join(str((a.project/x).resolve()) for x in pp.split(os.pathsep))
with tempfile.TemporaryDirectory() as t:
 d=Path(t);env['LEAN_PATH']=str(d)+os.pathsep+str(a.theory.resolve())+os.pathsep+deps
 print(hashlib.sha256(source.read_bytes()).hexdigest(),source.name)
 run(['lean','-DwarningAsError=true','-o',str(d/'BlindUnivariate.olean'),source.name],source.parent,env)
 code='import BlindUnivariate\nimport Lean\nopen Lean Elab Command in\nrun_cmd do\n  let ax ← Lean.collectAxioms `'+name+'\n  IO.println s!"BlindUnivariate | '+name+' | {ax}"\n'
 (d/'Audit.lean').write_text(code);print(run(['lean','Audit.lean'],d,env).strip())
 print(run(['leanchecker','-v','BlindUnivariate'],d,env).strip())
 print('PASS | 1 named module independently replayed')
