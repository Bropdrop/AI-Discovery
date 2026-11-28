"""Verify the exact public candidate, all shipped manifests, and both evidence containers."""
import argparse
import datetime
import hashlib
import json
import os
import re
import subprocess
import tempfile
import urllib.request
import zipfile
from pathlib import Path

TIP = "1cf8996189c52b94b5189ebdd9c1d3f8ab76ea0d"
BRANCH = "review/governed-discovery-v0.1.0-rc.1"
STUDY = Path("studies/governed-discovery")
RELEASE = Path("releases/v0.1.0-rc.1")
REVIEW = Path("reviews/v0.1.0-rc.1")
ENV = dict(os.environ, GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
           GIT_TERMINAL_PROMPT="0", PYTHONDONTWRITEBYTECODE="1")

def require(condition, message):
    if not condition:
        raise ValueError(message)

def git(*args, cwd=None):
    return subprocess.check_output(["git", "-c", "credential.helper=", *args],
                                  cwd=cwd, env=ENV, text=True).strip()

def sha(data):
    return hashlib.sha256(data).hexdigest()

def check_manifest(root, path):
    checked = set()
    for line in (root / path).read_text().splitlines():
        digest, file = line.split("  ", 1)
        rel = Path(file)
        require(not rel.is_absolute() and ".." not in rel.parts and rel not in checked, file)
        require(sha((root / rel).read_bytes()) == digest, str(rel))
        checked.add(rel)
    print(path, len(checked), "hashes matched")
    return checked

def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full-catalog", action="store_true",
                        help="Also fetch both pinned public discovery inputs and repeat the full scan")
    args = parser.parse_args()
    print(datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"), flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        repo = work / "public"
        git("clone", "--quiet", "--single-branch", "--branch", BRANCH,
            "https://github.com/Bropdrop/AI-Discovery.git", str(repo))
        git("checkout", "--quiet", "--detach", TIP, cwd=repo)
        require(git("rev-parse", "HEAD", cwd=repo) == TIP, "Checkout mismatch")
        print("Anonymous checkout", TIP)
        covered = set()
        for file in [RELEASE/"SHA256SUMS", RELEASE/"ASSETS.sha256", REVIEW/"SHA256SUMS"]:
            covered.update(check_manifest(repo, file))
            covered.add(file)
        files = {Path(f) for f in git("ls-files", cwd=repo).splitlines()}
        require(covered == files, "Manifest union differs from full committed tree")
        print("Exact manifest coverage of", len(files), "tracked files, including manifests")
        check_manifest(repo/STUDY, Path("governance/baseline-lean.sha256"))
        subprocess.run(["python3", "registry/validate.py"], cwd=repo, check=True, env=ENV)
        subprocess.run(["python3", "governance/check_baseline.py"], cwd=repo/STUDY, check=True, env=ENV)
        original = json.loads((repo/REVIEW/"public-retrieval.json").read_text())
        for asset in original["assets"]:
            with urllib.request.urlopen(asset["url"], timeout=60) as resp:
                data = resp.read()
            require(len(data) == asset["bytes"] and sha(data) == asset["sha256"], asset["file"])
            require(data == (repo/RELEASE/asset["file"]).read_bytes(), "HTTP/checkout differ")
        bundle = next((repo/RELEASE).glob("*.bundle"))
        git("bundle", "verify", str(bundle), cwd=repo)
        restored = work/"from-bundle"
        git("clone", "--quiet", "-b", BRANCH, str(bundle), str(restored))
        source = (repo/RELEASE/"SOURCE_COMMIT").read_text().strip()
        require(git("rev-parse","HEAD",cwd=restored) == source == original["bundled_source"],
                "Bundle source mismatch")
        with zipfile.ZipFile(next((repo/RELEASE).glob("*.zip"))) as archive:
            require(archive.testzip() is None and archive.comment.decode() == source, "ZIP integrity")
            zipped = {str(Path(f).relative_to("AI-Discovery-v0.1.0-rc.1")): archive.read(f)
                      for f in archive.namelist() if not f.endswith("/")}
            names = git("ls-files", cwd=restored).splitlines()
            require(set(names) == set(zipped), "ZIP and bundle file sets differ")
            for name in names:
                require((restored/name).read_bytes() == zipped[name], name)
        print("HTTP assets, ZIP and restored bundle:", len(names), "identical source files")
        for log in [repo/STUDY/"verification/iii/full-replay.txt", repo/REVIEW/"public-checkout-replay.txt"]:
            rows = re.findall(r"^([\da-f]{64}) (\w+\.lean)$", log.read_text(), re.M)
            require(len(rows) == 61 and all(sha((repo/STUDY/"lean"/n).read_bytes()) == h for h,n in rows), str(log))
        engine = repo/STUDY/"engine"
        subprocess.run(["python3","replay_sample.py"], cwd=engine, check=True, env=ENV)
        if args.full_catalog:
            inputs = work/"inputs"
            output = work/"results"
            subprocess.run(["python3","fetch_inputs.py",str(inputs)],cwd=engine,env=ENV,check=True)
            subprocess.run(["python3","discover.py","--catalog",str(inputs/"catalog.json"),
                            "--seq-root",str(inputs/"seq"),"--oeis-revision","091a90f51479669655f4e46343867ea2abd5d4ff",
                            "--output-dir",str(output)],cwd=engine,env=ENV,check=True)
            for name in ["summary.json","matches.jsonl"]:
                require((output/name).read_bytes() == (engine/"results/full"/name).read_bytes(), name)
            print("Full catalog matches and all recorded input hashes reproduced.")
        print("PASS")

if __name__ == "__main__":
    run()
