"""Compile the three value-classification modules and their complete historical source closure."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent

def run(studies,project):
    base=studies/'governed-discovery'
    old={}
    for folder in ('governed-discovery','discovery-iv','discovery-v'):
        old.update({p.stem:p for p in (studies/folder/'lean').glob('*.lean')})
    new={p.stem:p for p in (ROOT/'lean').glob('*.lean')}
    targets=dict(new)
    todo=list(new)
    while todo:
        n=todo.pop()
        for dep in re.findall(r'^import\s+([.\w]+)',targets[n].read_text(),re.M):
            if dep in old and dep not in targets:
                targets[dep]=old[dep]
                todo.append(dep)
    files={f'lean/{name}.lean':p for name,p in targets.items()}
    files.update({'verify.py':base/'verify.py','dependencies/pins.json':base/'dependencies/pins.json'})
    hashes={k:hashlib.sha256(v.read_bytes()).hexdigest() for k,v in files.items()}
    expected=json.loads((ROOT/'verification'/'inputs.json').read_text())
    if hashes != expected:
        raise ValueError('Historical inputs or local Lean sources differ from the frozen input lock.')
    with tempfile.TemporaryDirectory(prefix='discovery-vi-values-') as tmp:
        stage=Path(tmp)
        for n,src in files.items():
            out=stage/n
            out.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(src,out)
        subprocess.run([sys.executable,'-I',stage/'verify.py','--project',project.resolve()],check=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--studies',type=Path,required=True)
    parser.add_argument('--project',type=Path,required=True)
    args=parser.parse_args()
    run(args.studies,args.project)
