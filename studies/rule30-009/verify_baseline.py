"""Verify all preserved study and release manifests against anonymous immutable GitHub URLs."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import datetime, hashlib, json, subprocess, urllib.request
root=Path(__file__).resolve().parents[2]
commit='73565e7ebdf5952b5974c9b13ad8b55a3899a63f'
def git(*args):return subprocess.check_output(['git',*args],cwd=root,text=True).strip()
def fetch(url):
    for k in range(3):
        try:
            with urllib.request.urlopen(url,timeout=90) as response:return response.read()
        except OSError:
            if k==2:raise
def digest(data):return hashlib.sha256(data).hexdigest()
remote='https://raw.githubusercontent.com/Bropdrop/AI-Discovery/'+commit+'/'
pr=json.loads(fetch('https://api.github.com/repos/Bropdrop/AI-Discovery/pulls/12'))
assert pr['head']['sha']==commit and pr['draft'] and pr['state']=='open' and not pr['merged']
names=git('ls-tree','-r','--name-only',commit,'studies','releases').splitlines()
manifests=[p for p in names if p.endswith('/SHA256SUMS')]
hashes={}
for manifest in manifests:
    f=root/manifest
    hashes[manifest]=digest(f.read_bytes())
    for line in f.read_text().splitlines():
        h,name=line.split(None,1)
        hashes[str((f.parent/name.strip().lstrip('*')).relative_to(root))]=h
# Include every tracked file, even when a historical manifest intentionally omitted itself or a file.
for name in names:
    hashes.setdefault(name,digest((root/name).read_bytes()))
def verify(pair):
    n,h=pair
    assert digest((root/n).read_bytes())==h and digest(fetch(remote+n))==h,n
with ThreadPoolExecutor(6) as ex:list(ex.map(verify,hashes.items()))
trees=json.loads((root/'releases/RULE30-008/verification/public-retrieval.json').read_text())['study_trees_with_passing_manifests_in_both_archives']
for path,h in trees.items():
    assert git('rev-parse',commit+':'+path)==h
for receipt in (root/'releases').glob('*/verification/public-retrieval.json'):
    data=json.loads(receipt.read_text())
    for key,value in data.items():
        if isinstance(value,dict):
            for path,h in value.items():
                if path in trees and isinstance(h,str) and len(h)==40:assert trees[path]==h,(receipt,path)
tree=json.loads(fetch('https://api.github.com/repos/Bropdrop/AI-Discovery/git/trees/'+git('rev-parse',commit+'^{tree}')+'?recursive=1'))
assert not tree['truncated']
remote_tree={n['path']:n['sha'] for n in tree['tree']}
assert tree['sha']==git('rev-parse',commit+'^{tree}')
for name in names: assert remote_tree[name]==git('rev-parse',commit+':'+name),name
history=git('log','--format=%H',commit,'--','studies','releases').splitlines()
def history_tree(c):
    obj=json.loads(fetch('https://api.github.com/repos/Bropdrop/AI-Discovery/git/commits/'+c))
    assert obj['sha']==c and obj['tree']['sha']==git('rev-parse',c+'^{tree}')
    return c,obj['tree']['sha']
with ThreadPoolExecutor(4) as ex: roots=dict(ex.map(history_tree,history))
print(json.dumps(dict(utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),commit=commit,pr=pr['html_url'],draft=True,state='open',raw_prefix=remote,study_trees=trees,historical_root_trees=roots,manifests=manifests,verified_sha256=hashes),indent=2))
