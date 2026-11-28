"""Build evidence from a Git commit, or verify public downloads by restoring an empty repository."""
import argparse
from datetime import UTC, datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import urllib.parse
import urllib.request
import zipfile

VERSION = "v0.4.0-rc.1"
PRIOR = "d3a6e72aa5f7a902098380e59bae5f3737733d63"
PROOF = "f71ced2aa83a14ef4ab9f4292b37ba172761e9e8"
OWNER_REPO = "Bropdrop/AI-Discovery"
DOCS = "preservation/" + VERSION
ORIGINAL = "releases/" + VERSION
PUBLIC_DIR = ORIGINAL + "/preservation"
LIGHT = "Governed-Discovery-Review-" + VERSION + ".zip"
FULL = "AI-Discovery-Full-Snapshot-" + VERSION + ".zip"
BUNDLE = "AI-Discovery-Complete-" + VERSION + ".bundle"
METADATA = ("SOURCE_COMMIT", "SOURCE-FILES.sha256", "REVIEW-FILES.sha256")
FILES = (*METADATA, LIGHT, FULL, BUNDLE)
REF = "preserved-research"

def require(test, message):
    if not test:
        raise ValueError(message)

def git(repo, *args, env=None):
    return subprocess.check_output(["git", "-c", "credential.helper=", "-C", str(repo), *map(str,args)], env=env)

def tree(repo, ref):
    rows = {}
    for line in git(repo, "ls-tree", "-r", "-z", ref).split(b"\0"):
        if not line:
            continue
        header, path = line.split(b"\t",1)
        mode, kind, oid = header.decode().split()
        require(kind == "blob" and mode in {"100644","100755"}, "Unsupported tree entry")
        rows[path.decode()] = (mode,oid)
    return rows

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def ledger(rows):
    return "".join(f"{digest}  {name}\n" for name,digest in sorted(rows.items())).encode()

def read_ledger(data):
    rows = {}
    for line in data.decode().splitlines():
        digest, path = line.split("  ",1)
        require(re.fullmatch("[a-f0-9]{64}",digest) and path not in rows, "Invalid digest row")
        rows[path] = digest
    return rows

def exact_id(value):
    require(re.fullmatch("[a-f0-9]{40}",value) is not None, "Provide a full commit SHA")
    return value

def review_paths(repo, commit, entries):
    previous = git(repo, "show", f"{PRIOR}:{ORIGINAL}/PAYLOAD.sha256")
    paths = read_ledger(previous)
    require(all(entries[p] == old for p,old in tree(repo, PRIOR).items()), "A previously qualified path changed")
    return set(paths) | {p for p in entries if p.startswith(DOCS+"/")}

def check_zip(path, source, selected, entries):
    result = {}
    with zipfile.ZipFile(path) as z:
        require(z.comment.decode() == source, "ZIP comment differs from source")
        for info in z.infolist():
            if info.is_dir():
                continue
            require(info.filename.startswith(path.stem+"/"), "Unexpected ZIP root")
            name = info.filename[len(path.stem)+1:]
            require(name in selected and name not in result, "Unexpected ZIP member")
            data = z.read(info)
            mode, oid = entries[name]
            require(blob(data) == oid, f"Wrong Git blob for {name}")
            require(bool((info.external_attr >> 16) & 0o111) == (mode == "100755"), f"Wrong executable bit for {name}")
            result[name] = sha(data)
    require(result.keys() == selected, "Incomplete ZIP export")
    return result

def build(repo, source, out):
    source = exact_id(source)
    require(git(repo, "rev-parse", "--is-shallow-repository").strip()==b"false", "Full history is required")
    git(repo, "merge-base", "--is-ancestor", PRIOR, source)
    entries = tree(repo, source)
    paths = review_paths(repo, source, entries)
    require(not any(p.startswith(PUBLIC_DIR+"/") for p in entries), "Select the pre-packaging research commit")
    out.mkdir(parents=True, exist_ok=True)
    require(not any(out.iterdir()), "Output directory must be empty")
    for name, selection, args, manifest in [(LIGHT,paths,sorted(paths),"REVIEW-FILES.sha256"),
                                           (FULL,set(entries),[],"SOURCE-FILES.sha256")]:
        path=out/name
        git(repo,"archive","--format=zip","--prefix="+path.stem+"/","--output="+str(path),source,*args)
        (out/manifest).write_bytes(ledger(check_zip(path,source,selection,entries)))
    with tempfile.TemporaryDirectory() as temp:
        bare=Path(temp)/"export.git"
        git(repo,"clone","--quiet","--shared","--bare","--no-tags",repo,bare)
        git(bare,"update-ref","refs/heads/"+REF,source)
        git(bare,"-c","pack.threads=1","bundle","create",out/BUNDLE,"refs/heads/"+REF)
    (out/"SOURCE_COMMIT").write_text(source+"\n")
    (out/"SHA256SUMS").write_bytes(ledger({n:sha((out/n).read_bytes()) for n in FILES}))

def anonymous(home):
    env={"HOME":str(home),"PATH":os.environ.get("PATH",os.defpath),"LC_ALL":"C",
         "GIT_CONFIG_GLOBAL":os.devnull,"GIT_CONFIG_NOSYSTEM":"1","GIT_TERMINAL_PROMPT":"0",
         "GIT_ALLOW_PROTOCOL":"file"}
    proxies={}
    for scheme in ("http","https","all"):
        url=os.environ.get(scheme+"_proxy") or os.environ.get(scheme.upper()+"_PROXY")
        if url and urllib.parse.urlsplit(url).hostname and not urllib.parse.urlsplit(url).username and not urllib.parse.urlsplit(url).password:
            proxies[scheme]=url
    return env,urllib.request.build_opener(urllib.request.ProxyHandler(proxies))

def utc():
    return datetime.now(UTC).isoformat(timespec="seconds")

def verify(packaging, out, receipt):
    packaging=exact_id(packaging)
    out.mkdir(parents=True,exist_ok=True)
    require(not any(out.iterdir()) and not receipt.exists(),"Use fresh output paths")
    started=utc()
    with tempfile.TemporaryDirectory() as temp:
        tmp=Path(temp)
        env,opener=anonymous(tmp)
        def get(url):
            request=urllib.request.Request(url,headers={"User-Agent":"AI-Discovery-preservation","Accept":"*/*"})
            with opener.open(request,timeout=120) as response:
                return response.read()
        api=f"https://api.github.com/repos/{OWNER_REPO}/git/"
        commit=json.loads(get(api+"commits/"+packaging))
        require(commit["sha"]==packaging,"Unexpected packaging commit")
        listing=json.loads(get(api+"trees/"+commit["tree"]["sha"]+"?recursive=1"))
        require(not listing["truncated"],"Incomplete public tree")
        remote={a["path"]:a["sha"] for a in listing["tree"] if a["type"]=="blob"}
        assets={}
        for name in ("SHA256SUMS",*FILES):
            path=PUBLIC_DIR+"/"+name
            url=f"https://raw.githubusercontent.com/{OWNER_REPO}/{packaging}/{path}"
            data=get(url)
            require(blob(data)==remote[path],f"Public blob mismatch for {name}")
            (out/name).write_bytes(data)
            assets[name]=dict(url=url,bytes=len(data),sha256=sha(data))
        expected=read_ledger((out/"SHA256SUMS").read_bytes())
        require(expected=={n:assets[n]["sha256"] for n in FILES},"Outer manifest mismatch")
        source=exact_id((out/"SOURCE_COMMIT").read_text().strip())
        require([p["sha"] for p in commit["parents"]]==[source],"Packaging does not follow the source commit")
        empty=tmp/"empty.git"
        git(tmp,"init","--quiet","--bare",empty,env=env)
        git(empty,"bundle","verify",out/BUNDLE,env=env)
        heads=git(empty,"bundle","list-heads",out/BUNDLE,env=env).decode().splitlines()
        require(heads==[source+" refs/heads/"+REF],"Unexpected archive branch")
        git(empty,"fetch","--quiet","--no-tags",out/BUNDLE,f"refs/heads/{REF}:refs/heads/{REF}",env=env)
        git(empty,"symbolic-ref","HEAD","refs/heads/"+REF,env=env)
        git(empty,"fsck","--full","--strict",env=env)
        require(git(empty,"rev-parse","HEAD",env=env).decode().strip()==source,"Recovery SHA mismatch")
        entries=tree(empty,source)
        selected=review_paths(empty,source,entries)
        for name,paths,manifest in [(LIGHT,selected,"REVIEW-FILES.sha256"),(FULL,set(entries),"SOURCE-FILES.sha256")]:
            rows=check_zip(out/name,source,paths,entries)
            require(ledger(rows)==(out/manifest).read_bytes(),"ZIP/manifest mismatch")
        for keep in (PRIOR,PROOF):
            git(empty,"merge-base","--is-ancestor",keep,source,env=env)
        report=dict(result="PASS",started_utc=started,completed_utc=utc(),packaging_commit=packaging,
                    recovered_commit=source,verified_proof_commit=PROOF,previous_review_head=PRIOR,
                    previous_paths_preserved=len(tree(empty,PRIOR)),complete_tree_files=len(entries),
                    lightweight_files=len(selected),recovered_commits=int(git(empty,"rev-list","--count","HEAD",env=env)),
                    recovered_tree=git(empty,"rev-parse","HEAD^{tree}",env=env).decode().strip(),assets=assets,
                    recovery="Read-only credential-free HTTPS downloads. Bundle verified in an empty Git repository with no prerequisites, restored locally and checked with git fsck --full --strict. Both ZIPs verified against every selected Git blob and executable bit. No Lean compilation or additional experiments.")
    receipt.parent.mkdir(parents=True,exist_ok=True)
    receipt.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
    print("PASS",source,report["complete_tree_files"],"full snapshot files",report["lightweight_files"],"review files")

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    cmds=p.add_subparsers(dest="cmd",required=True)
    for name in ("build","verify"):
        c=cmds.add_parser(name)
        c.add_argument("commit")
        c.add_argument("--out",required=True,type=Path)
        if name=="verify":
            c.add_argument("--receipt",required=True,type=Path)
    args=p.parse_args()
    if args.cmd=="build":
        root=Path(git(Path.cwd(),"rev-parse","--show-toplevel").decode().strip())
        build(root,args.commit,args.out.resolve())
    else:
        verify(args.commit,args.out.resolve(),args.receipt.resolve())
