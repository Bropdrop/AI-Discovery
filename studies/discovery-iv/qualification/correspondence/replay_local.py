"""Replay the exported modules separately, using the prebuilt pinned dependencies."""
import argparse,os,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--checkout',type=Path,required=True);p.add_argument('--build',type=Path,required=True);p.add_argument('--project',type=Path,required=True);p.add_argument('--lean-bin',type=Path,required=True);a=p.parse_args()
env=dict(os.environ,PATH=str(a.lean_bin.resolve())+os.pathsep+os.environ['PATH'])
cmd=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],env=env,cwd=a.project,text=True).strip()
env['LEAN_PATH']=str(a.build.resolve())+os.pathsep+os.pathsep.join(str((a.project/d).resolve()) for d in cmd.split(os.pathsep))
mods=sorted(m.stem for m in (a.checkout/'studies/governed-discovery/lean').glob('*.lean'))
for m in mods:
 print('replaying',m,flush=True)
 subprocess.run(['leanchecker','-v',m],check=True,env=env,cwd=a.checkout/'studies/governed-discovery/lean')
print('PASS',len(mods),'modules',flush=True)
