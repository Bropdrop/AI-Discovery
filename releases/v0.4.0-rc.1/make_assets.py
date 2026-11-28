"""Export commit-addressed research, a digest for each payload, and an incremental Git bundle."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile
import zipfile

VERSION = "v0.4.0-rc.1"
REL = Path("releases") / VERSION
BASE = "bc130307d944c80306610a472ac077fd9729fcea"
BRANCH = "research/governed-discovery-v0.4.0-rc.1"
NAME = "Discovery-VI-Evidence-" + VERSION
INCLUDE = ["studies", "publications", "registry", "governance", "PROVENANCE.md",
           "README.md", "DISCOVERY-IV.md", "DISCOVERY-V.md", "DISCOVERY-VI.md",
           str(REL / "README.md"), str(REL / "make_assets.py"),
           "reviews/v0.4.0-rc.1/verify_public.py"]

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *map(str, args)])

def make(repo, revision, output):
    commit = git(repo, "rev-parse", "--verify", revision+"^{commit}").decode().strip()
    git(repo, "merge-base", "--is-ancestor", BASE, commit)
    output.mkdir(parents=True, exist_ok=True)
    archive = output / (NAME + ".zip")
    bundle = output / ("AI-Discovery-" + VERSION + ".bundle")
    if any((output/name).exists() for name in [archive.name,bundle.name,"PAYLOAD.sha256","ASSETS.sha256","SOURCE_COMMIT"]):
        raise FileExistsError("Use a new output directory")
    with tempfile.TemporaryDirectory() as tmp:
        inner=Path(tmp) / "tree.zip"
        git(repo, "archive", "--format=zip", "--prefix="+NAME+"/", "--output="+str(inner), commit, *INCLUDE)
        with zipfile.ZipFile(inner) as src, zipfile.ZipFile(archive, "x") as out:
            out.comment=commit.encode("ascii")
            ledger=[]
            for info in src.infolist():
                data=src.read(info)
                out.writestr(info, data)
                if not info.is_dir():
                    ledger.append((info.filename.split("/",1)[1],hashlib.sha256(data).hexdigest()))
            text="".join(digest+"  "+path+"\n" for path,digest in sorted(ledger))
            entry=zipfile.ZipInfo(NAME+"/PAYLOAD.sha256",src.infolist()[0].date_time)
            entry.external_attr=0o100644<<16
            out.writestr(entry,text,compress_type=zipfile.ZIP_DEFLATED)
        (output/"PAYLOAD.sha256").write_text(text)
        bare=Path(tmp)/"bundle.git"
        git(repo,"clone","--quiet","--bare","--shared","--no-tags",str(repo.resolve()),str(bare))
        git(bare,"update-ref","refs/heads/"+BRANCH,commit)
        git(bare,"-c","pack.threads=1","bundle","create",bundle.resolve(),"refs/heads/"+BRANCH,"^"+BASE)
        git(repo,"bundle","verify",bundle.resolve())
    (output/"SOURCE_COMMIT").write_text(commit+"\n")
    files=[archive,bundle,output/"PAYLOAD.sha256",output/"SOURCE_COMMIT"]
    rows=[]
    for f in files:
        digest=hashlib.sha256(f.read_bytes()).hexdigest()
        rows.append(digest+"  "+str(REL / f.name)+"\n")
        print(digest,f.name,f.stat().st_size)
    (output/"ASSETS.sha256").write_text("".join(rows))

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source",required=True)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    root=Path(git(Path.cwd(),"rev-parse","--show-toplevel").decode().strip())
    make(root,args.source,args.output.resolve())
