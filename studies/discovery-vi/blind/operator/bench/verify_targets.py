"""Generate and independently replay every decisive preassigned normalized-map certificate."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

COMMIT='bc130307d944c80306610a472ac077fd9729fcea'
BASE_MODULES=['PolynomialRigidity','PointedPolynomialExistence','PolynomialMapCertificate',
              'A363560Source','BivariateEliminant','ClearedDiscrepancy',
              'BivariateRigidity','BivariateMapCertificate']

def execute(args):
    root=args.release.resolve()
    catalog=root/'studies/discovery-v/catalog'
    rev=subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip()
    if rev!=COMMIT:raise ValueError(f'Expected the pinned Discovery V release {COMMIT}')
    project=args.project.resolve()
    for pin in json.loads((catalog/'sources/dependency-pins.json').read_text()):
        location=project if pin['name']=='formal-conjectures' else project/'.lake/packages'/pin['name']
        if subprocess.check_output(['git','rev-parse','HEAD'],cwd=location,text=True).strip()!=pin['commit']:
            raise ValueError(f"Wrong dependency {pin['name']}")
    sys.path.insert(0,str(catalog/'engine'))
    from audit import write_audit
    from generate_lean import declaration
    from generate_bivariate import render
    cases=json.loads(args.predictions.read_text())
    dataset=json.loads(args.ledger.read_text())
    keys={(r['id'],r['kind'],r['arity'],r['modulus']) for r in cases if r['prediction'] in ('equal','different')}
    out=args.out.resolve()
    out.mkdir(parents=True,exist_ok=False)
    generated=out/'generated';generated.mkdir()
    declarations=[]
    for item in dataset:
        sid=item['id']
        for idx,form in enumerate(item['forms']):
            if len(form['rows'])!=1:continue
            for k,d,m,w in form['models']:
                if (sid,k,d,m) in keys:
                    # The opaque case ID and zero-based form index identify the source.
                    declarations.append(declaration(f'{sid}_map{idx}',form['rows'],k,d,m,w))
        source=render(item,keys)
        if source:(generated/(sid+'Blind.lean')).write_text(source)
    if declarations:
        (generated/'BlindUnivariate.lean').write_text('import A363560Source\n'
                'namespace GovernedDiscovery.HeldOutPolynomialCertificates\n'
                'open GovernedDiscovery.PolynomialRigidity GovernedDiscovery.PolynomialMapCertificate\n'
                +'\n'.join(declarations)+'\nend GovernedDiscovery.HeldOutPolynomialCertificates\n')
    files=sorted(generated.glob('*.lean'))
    declared=sum(sum(l.startswith('theorem ') for l in p.read_text().splitlines()) for p in files)
    lock={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in files}
    (out/'generated-hashes.json').write_text(json.dumps(lock,indent=2,sort_keys=True)+'\n')
    print(f'{len(keys)} decisive primary targets, {declared} normalized-map theorem declarations.',flush=True)
    if not files:return
    lake=str(Path(shutil.which(args.lake) or args.lake).resolve())
    def envquery(command):
        return subprocess.check_output([lake,'env',*command],cwd=project,text=True).strip()
    lean=Path(envquery(['which','lean']))
    checker=envquery(['which','leanchecker'])
    version=envquery(['lean','--version'])
    if '4.33.1' not in version or '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version:
        raise ValueError(f'Compiler mismatch {version}')
    print(version,flush=True)
    paths=[str((project/p).resolve()) for p in envquery(['printenv','LEAN_PATH']).split(os.pathsep) if p]
    inputs=[]
    for name in BASE_MODULES:
        path=catalog/'lean'/(name+'.lean')
        if not path.exists():path=catalog/'sources/formal'/(name+'.lean')
        inputs.append(path)
    with tempfile.TemporaryDirectory(prefix='blind-certificate-replay-') as tmp:
        tmp=Path(tmp);env=os.environ.copy()
        env['LEAN_PATH']=os.pathsep.join([str(tmp),*paths])
        env['PATH']=os.pathsep.join([str(lean.parent),env.get('PATH','')])
        names=[]
        for p in [*inputs,*files]:
            name=p.stem; names.append(name)
            if re.search(r'\b(sorry|admit|axiom|native_decide)\b',p.read_text()):raise ValueError(f'Forbidden token in {name}')
            shutil.copyfile(p,tmp/p.name)
            subprocess.run([str(lean),'-DwarningAsError=true','-o',name+'.olean',p.name],check=True,cwd=tmp,env=env)
        print(f'Source scan passed {len(names)} modules.',flush=True)
        audit=tmp/'AuditBlind.lean';write_audit(audit,names)
        subprocess.run([str(lean),'-DwarningAsError=true',audit.name],cwd=tmp,env=env,check=True)
        for n in names:subprocess.run([checker,'-v',n],cwd=tmp,env=env,check=True)
        print(f'All {len(names)} modules passed independent leanchecker replay.',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ('ledger','predictions','out','release','project'):p.add_argument('--'+arg,required=True,type=Path)
    p.add_argument('--lake',default='lake')
    t=time.monotonic();execute(p.parse_args());print(f'End-to-end proof verification wall seconds {time.monotonic()-t:.3f}.')
