"""Compile the source closure and regenerate model certificates in a fresh temporary directory."""
import argparse
import concurrent.futures
import hashlib
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from audit import write_audit
from generate_lean import render, SAMPLE
from generate_bivariate import generate, SAMPLE as BIVARIATE_SAMPLE

ROOT=Path(__file__).resolve().parent.parent
MATHLIB='0df444a360eaa60ab8c11dca51a86af692955474'
VERSION='4.33.1'
ORDER=['PolynomialRigidity','PointedPolynomialExistence','PolynomialMapCertificate',
       'ClearedDiscrepancy','BivariateEliminant','BivariateRigidity','BivariateMapCertificate',
       'A119370Bivariate','A363560Source','ReflectedSource','ReflectedExistence','ReflectedCatalan']

def file_sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()

def check(args):
    project=args.project.resolve()
    for pin in json.loads((ROOT/'sources/dependency-pins.json').read_text()):
        path=project if pin['name']=='formal-conjectures' else project/'.lake'/'packages'/pin['name']
        head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=path,text=True).strip()
        if head!=pin['commit']:raise ValueError(f'Checkout revision mismatch for {pin["name"]}')
    pkgs=json.loads((project/'lake-manifest.json').read_text())['packages']
    if not any(p['name']=='mathlib' and p['rev']==MATHLIB for p in pkgs):
        raise ValueError('Mathlib revision differs from the release pin.')
    lake=str(Path(shutil.which(args.lake) or args.lake).resolve())
    def envquery(command):
        return subprocess.check_output([lake,'env',*command],cwd=project,text=True).strip()
    version=envquery(['lean','--version'])
    if f'version {VERSION},' not in version and f'version {VERSION} ' not in version:
        raise ValueError(f'Compiler version mismatch: {version}')
    print(version,flush=True)
    paths=[str((project/s).resolve()) for s in envquery(['printenv','LEAN_PATH']).split(os.pathsep) if s]
    lean=envquery(['which','lean'])
    checker=envquery(['which','leanchecker'])
    ledger=json.loads(args.ledger.read_text())
    sources={}
    for name in ORDER:
        matches=[p for folder in (ROOT/'lean',ROOT/'sources/formal') if (p:=folder/(name+'.lean')).exists()]
        if len(matches)!=1: raise ValueError(f'Expected one copy of {name}')
        sources[name]=matches[0]
    with tempfile.TemporaryDirectory(prefix='oeis-polynomial-maps-') as tmp:
        tmp=Path(tmp); env=os.environ.copy();env['LEAN_PATH']=os.pathsep.join([str(tmp),*paths])
        env['PATH']=os.pathsep.join([str(Path(lean).parent),env.get('PATH','')])
        def compile_file(path):
            forbidden=re.search(r"\b(sorry|admit|axiom|native_decide)\b",path.read_text())
            if forbidden: raise ValueError(f'{path.name} contains {forbidden.group()}')
            local=tmp/path.name
            if local!=path:shutil.copyfile(path,local)
            result=subprocess.run([lean,'-DwarningAsError=true','-o',str(tmp/(path.stem+'.olean')),str(local)],
                                  stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,env=env,cwd=tmp)
            if result.returncode:raise RuntimeError(f'{path.name}:\n{result.stdout}')
            if 'sorryAx' in result.stdout:raise RuntimeError(f'Unexpected proof placeholder in {path.name}')
            return result.stdout
        for name,path in sources.items():
            print(name,file_sha(path),flush=True); print(compile_file(path),end='')
        u=tmp/'GeneratedPolynomialCertificates.lean';u.write_text(render(ledger,None if args.all else SAMPLE))
        print(u.name,file_sha(u),flush=True);print(compile_file(u),end='')
        gen=tmp/'bivariate';total=generate(ledger,gen,None if args.all else BIVARIATE_SAMPLE)
        files=sorted(gen.glob('*.lean'))
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            for src,msg in zip(files,pool.map(compile_file,files)):
                print(src.name,file_sha(src),flush=True)
                if msg:print(msg,end='')
        names=[*sources,u.stem,*[p.stem for p in files]]
        print(f'Source scan passed for {len(names)} modules.',flush=True)
        audit=tmp/'AuditGeneratedGrid.lean'
        write_audit(audit,names)
        subprocess.run([lean,'-DwarningAsError=true',audit.name],env=env,cwd=tmp,check=True)
        def replay(name):
            res=subprocess.run([checker,'-v',name],env=env,cwd=tmp,stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT,text=True)
            if res.returncode: raise RuntimeError(f'{name}: {res.stdout}')
            return name
        with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
            for name in pool.map(replay,names):
                print(f'leanchecker passed {name}',flush=True)
        print(f'{u.read_text().count(chr(10)+"theorem ")-1} univariate comparisons, '
              f'one cubic source bridge, {total} bivariate comparisons compiled.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--project',type=Path,required=True,help='Prepared pinned Mathlib dependency project')
    p.add_argument('--lake',default='lake')
    p.add_argument('--ledger',type=Path,default=ROOT/'results/ledger.json')
    p.add_argument('--all',action='store_true');p.add_argument('--jobs',type=int,default=2)
    check(p.parse_args())
