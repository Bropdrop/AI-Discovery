"""Build maximal preserved assemblies; extract the local proof/type dependency graphs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, json, os, subprocess, sys
here = Path(__file__).resolve().parent
kit = Path(sys.argv[1]).resolve()
def run(*args, cwd=kit):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()
assert run('git','rev-parse','HEAD') == '5fb591588cfa869bfdc47946799b5ddd70a903d1'
lib = run('lake','env','printenv','LEAN_PATH')
lean = str(Path(run('lake','env','lean','--print-prefix'))/'bin/lean')
def get(n, name):
    return (here.parent/('rule30-'+n)/name).read_text()
def imports(parts):
    return ''.join(s for part in parts for s in part.splitlines(True) if s.startswith('import ') and s.strip()!='import Rule30Submission')
def content(parts):
    return ''.join(s for part in parts for s in part.splitlines(True) if not s.startswith('import '))
anc=get('004','Ancestors.lean')
disc=get('003','Discrepancy.lean')
rig=get('006','Rigidity.lean')
assemblies={
 '004': imports([anc,disc])+get('001','Rule30Submission.lean')+get('002','Structural.lean').split('\n',1)[1]+content([disc,anc]),
 '006': imports([rig])+get('005','Rule30Submission.lean')+get('006','BaselineBridges.inc')+content([rig]),
 '006-transfer':get('006-transfer','Transfer.lean'),
 '008':get('007','Rule30Submission.lean')+get('008','Extension.lean').split('\n',1)[1]}
out={}
for tag,source in assemblies.items():
    digest=hashlib.sha256(source.encode()).hexdigest()
    assert digest+'  Rule30Submission.lean' in get(tag,'evidence/replay-primary.log'),tag
    with TemporaryDirectory() as tmp:
        d=Path(tmp)
        (d/'Rule30Submission.lean').write_text(source)
        env=dict(os.environ,LEAN_PATH=tmp+':'+lib)
        subprocess.run([lean,'-o','Rule30Submission.olean','Rule30Submission.lean'],cwd=d,env=env,check=True,stdout=sys.stderr)
        data=subprocess.check_output([lean,'--run',str(here/'DependencyIndex.lean')],cwd=d,env=env,text=True)
        nodes=sorted(json.loads(data),key=lambda n:n['name'])
        out[tag]=dict(assembled_sha256=digest,local_declarations=len(nodes),theorems=sum(n['theorem'] for n in nodes),nodes=nodes)
        print(tag,len(nodes),file=sys.stderr,flush=True)
print(json.dumps(out,indent=1))
