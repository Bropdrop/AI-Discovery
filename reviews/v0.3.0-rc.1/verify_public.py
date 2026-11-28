"""Retrieve the published artifacts without credentials and compare them with all Git source blobs."""
import argparse
import datetime
import hashlib
import json
import os
import subprocess
import tempfile
import urllib.request
import zipfile
from pathlib import Path

VERSION = "v0.3.0-rc.1"
PREFIX = "releases/" + VERSION + "/"
REPO = "https://github.com/Bropdrop/AI-Discovery.git"


def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(env, where, *args):
    return subprocess.check_output(["git", "-c", "credential.helper=", "-C", str(where), *args], env=env)


def payloads(path):
    with zipfile.ZipFile(path) as archive:
        if archive.testzip() is not None:
            raise ValueError("ZIP CRC validation failed")
        rows = {}
        for name in archive.namelist():
            if name.endswith("/"):
                continue
            relative = name.split("/", 1)[1]
            if relative in rows or ".." in Path(relative).parts:
                raise ValueError("ZIP member collides or escapes its root")
            rows[relative] = sha(archive.read(name))
        return rows, archive.comment.decode()


def check_ledger(path, rows):
    entries = {}
    for line in path.read_text().splitlines():
        expected, name = line.split("  ", 1)
        if rows.get(name) != expected:
            raise ValueError("Content mismatch: "+name)
        entries[name] = expected
    return entries


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packaging_commit")
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--artifacts", type=Path, help="Keep the direct downloads in this directory")
    args = parser.parse_args()
    start = stamp()
    env = {k:v for k,v in os.environ.items() if k not in ("GH_TOKEN","GITHUB_TOKEN","GIT_ASKPASS")}
    env.update(GIT_CONFIG_GLOBAL=os.devnull,GIT_CONFIG_NOSYSTEM="1",GIT_TERMINAL_PROMPT="0")
    with tempfile.TemporaryDirectory(prefix="public-discovery-retrieval-") as dest:
        temp = Path(dest)
        repo = temp/"repo"
        git(env,temp,"clone","--quiet","--no-checkout",REPO,str(repo))
        git(env,repo,"checkout","--quiet","--detach",args.packaging_commit)
        source = (repo/PREFIX/"SOURCE_COMMIT").read_text().strip()
        rows = {}
        folder = args.artifacts.resolve() if args.artifacts else temp/"downloads"
        folder.mkdir(parents=True, exist_ok=True)
        for line in (repo/PREFIX/"ASSETS.sha256").read_text().splitlines():
            expected, path = line.split("  ", 1)
            url = "https://raw.githubusercontent.com/Bropdrop/AI-Discovery/"+args.packaging_commit+"/"+path
            req = urllib.request.Request(url,headers={"User-Agent":"Public-Research-Evidence-Retrieval"})
            with urllib.request.urlopen(req,timeout=90) as r:
                data=r.read()
            if sha(data) != expected:
                raise ValueError("Download hash mismatch: "+path)
            rows[path]={"sha256":expected,"bytes":len(data),"public_url":url}
            output=folder/Path(path).name
            if output.exists() and sha(output.read_bytes())!=expected:
                raise FileExistsError(output)
            output.write_bytes(data)
        bundle = folder/f"AI-Discovery-{VERSION}.bundle"
        git(env,repo,"bundle","verify",str(bundle))
        restored=temp/"bundle-clone"
        git(env,temp,"clone","--quiet","--branch","research/governed-discovery-v0.3.0-rc.1",str(bundle),str(restored))
        if git(env,restored,"rev-parse","HEAD").decode().strip()!=source:
            raise ValueError("Incorrect Git bundle head")
        complete, embedded = payloads(folder/f"AI-Discovery-{VERSION}.zip")
        focused, focus_embedded = payloads(folder/f"Discovery-V-Evidence-{VERSION}.zip")
        files = git(env,restored,"ls-files","-z").decode().rstrip("\0").split("\0")
        if set(files)!=set(complete) or embedded!=source or focus_embedded!=source:
            raise ValueError("Complete ZIP or embedded source identity mismatch")
        for path in files:
            if sha((restored/path).read_bytes())!=complete[path]:
                raise ValueError("Bundle differs from complete ZIP: "+path)
        for path, digest in focused.items():
            if complete.get(path)!=digest:
                raise ValueError("Focused ZIP differs from complete ZIP: "+path)
        core = check_ledger(restored/PREFIX/"SHA256SUMS",complete)
        focus = check_ledger(restored/PREFIX/"LIGHTWEIGHT.sha256",focused)
        if set(core)!=(set(complete)-{PREFIX+"SHA256SUMS"}) or set(focus)!=(set(focused)-{PREFIX+"LIGHTWEIGHT.sha256"}):
            raise ValueError("ZIP manifest is incomplete")
        receipt={"started_utc":start,"completed_utc":stamp(),"public_repository":REPO,
                 "packaging_commit":args.packaging_commit,"evidence_source_commit":source,
                 "artifacts":rows,"full_zip_and_bundle_source_files":len(files),
                 "focused_zip_source_files":len(focused),"manifest_rows":[len(core),len(focus)],
                 "result":"PASS: anonymous direct downloads, Git bundle, ZIP CRCs, embedded source hashes, complete per-file manifests and source equality"}
        args.receipt.write_text(json.dumps(receipt,indent=2)+"\n")
        print(receipt["result"])


if __name__ == "__main__":
    main()
