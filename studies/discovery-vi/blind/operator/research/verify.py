"""Replay the four new mathematical modules and their complete prior local import closure."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

ROOT=Path(__file__).resolve().parent
REVISION='bc130307d944c80306610a472ac077fd9729fcea'
PRIOR=['PolynomialRigidity','PointedPolynomialExistence','PolynomialMapCertificate',
       'ReflectedSource','ReflectedExistence','ReflectedCatalan']

def verify(release,project,bin_dir):
    if subprocess.check_output(['git','rev-parse','HEAD'],cwd=release,text=True).strip()!=REVISION:
        raise ValueError('Incorrect baseline release')
    catalog=release/'studies/discovery-v/catalog'
    curated=release/'studies/governed-discovery'
    with tempfile.TemporaryDirectory(prefix='first-order-reflection-') as td:
        tmp=Path(td);(tmp/'lean').mkdir();(tmp/'dependencies').mkdir()
        shutil.copy(curated/'verify.py',tmp/'verify.py')
        shutil.copy(curated/'dependencies/pins.json',tmp/'dependencies/pins.json')
        for name in PRIOR:
            candidates=[catalog/sub/(name+'.lean') for sub in ['lean','sources/formal']]
            p=next(p for p in candidates if p.is_file())
            shutil.copy(p,tmp/'lean'/p.name)
        for p in (ROOT/'lean').glob('*.lean'):shutil.copy(p,tmp/'lean'/p.name)
        env=os.environ.copy()
        if bin_dir:env['PATH']=str(bin_dir.resolve())+os.pathsep+env.get('PATH','')
        subprocess.run([sys.executable,'-I',str(tmp/'verify.py'),'--project',str(project.resolve())],
                       env=env,cwd=tmp,check=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--release',required=True,type=Path);p.add_argument('--project',required=True,type=Path)
    p.add_argument('--bin-dir',type=Path)
    a=p.parse_args();t=time.monotonic();verify(a.release.resolve(),a.project,a.bin_dir)
    print(f'End-to-end verification wall seconds {time.monotonic()-t:.3f}.')
