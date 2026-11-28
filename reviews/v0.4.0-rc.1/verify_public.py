"""Anonymously download Discovery VI, audit all ZIP bytes, and reconstruct its Git source."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from urllib.parse import urlsplit
import urllib.request
import zipfile

VERSION = "v0.4.0-rc.1"
BASE = "bc130307d944c80306610a472ac077fd9729fcea"
REPOSITORY = "https://github.com/Bropdrop/AI-Discovery.git"
RAW = "https://raw.githubusercontent.com/Bropdrop/AI-Discovery"
PREFIX = f"releases/{VERSION}/"
BUNDLE_REF = f"refs/heads/research/governed-discovery-{VERSION}"
ZIP_ROOT = f"Discovery-VI-Evidence-{VERSION}"
ARCHIVE = ZIP_ROOT + ".zip"
BUNDLE = f"AI-Discovery-{VERSION}.bundle"
ASSETS = (ARCHIVE, BUNDLE, "PAYLOAD.sha256", "SOURCE_COMMIT", "ASSETS.sha256")
INCLUDE = ("studies", "publications", "registry", "governance", "PROVENANCE.md", "README.md",
           "DISCOVERY-IV.md", "DISCOVERY-V.md", "DISCOVERY-VI.md", PREFIX+"README.md",
           PREFIX+"make_assets.py", "reviews/v0.4.0-rc.1/verify_public.py")


def utc_now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")


def hash256(data):
    return hashlib.sha256(data).hexdigest()


def require(test, message):
    if not test:
        raise ValueError(message)


def anonymous_environment(home):
    # An empty home and an allowlist keep local Git rewrites, tokens, .netrc and askpass out.
    env = {"PATH": os.environ.get("PATH", os.defpath), "HOME": str(home), "LC_ALL": "C",
           "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1",
           "GIT_TERMINAL_PROMPT": "0", "GIT_ALLOW_PROTOCOL": "https:file"}
    proxies = {}
    for scheme in ("http", "https", "all"):
        url = os.environ.get(scheme+"_proxy") or os.environ.get(scheme.upper()+"_PROXY")
        if url and urlsplit(url).hostname and urlsplit(url).username is None and urlsplit(url).password is None:
            env[scheme+"_proxy"] = url
            proxies[scheme] = url
    for key in ("SSL_CERT_FILE", "SSL_CERT_DIR", "GIT_SSL_CAINFO"):
        if key in os.environ:
            env[key] = os.environ[key]
    opener = urllib.request.build_opener(urllib.request.ProxyHandler(proxies))
    return env, opener


def git(env, directory, *args, data=None):
    result = subprocess.run(["git", "-c", "credential.helper=", "-c", "core.askPass=", "-C",
                             str(directory), *map(str, args)], env=env, input=data,
                            capture_output=True, check=False)
    if result.returncode:
        # Never emit arbitrary transport diagnostics or the caller's environment into a receipt.
        raise ValueError(f"Git {args[0]} failed (exit {result.returncode})")
    return result.stdout


def commit_id(data):
    name = data.decode("ascii").strip()
    require(re.fullmatch("[0-9a-f]{40}", name), "Expected an exact 40-digit lowercase commit ID")
    return name


def tree(env, repo, commit, paths=()):
    files = {}
    for record in git(env, repo, "ls-tree", "-r", "-z", commit, "--", *paths).split(b"\0"):
        if record:
            description, path = record.split(b"\t", 1)
            mode, kind, oid = description.decode("ascii").split()
            require(kind == "blob", "A source path is not a Git blob")
            files[path.decode("utf-8")] = (mode, oid)
    return files


def parse_ledger(data):
    rows = {}
    for line in data.decode("utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(match is not None, "Malformed SHA-256 manifest entry")
        digest, name = match.groups()
        require(name not in rows, "Duplicate manifest entry")
        rows[name] = digest
    return rows


def verify_baseline(env, repo, baseline, commit):
    current = tree(env, repo, commit)
    for path, entry in baseline.items():
        require(current.get(path) == entry, f"Baseline mode or blob ID changed at {path}")
    return len(current) - len(baseline)


def check_bundle_header(bundle, source):
    with bundle.open("rb") as f:
        version = f.readline().rstrip(b"\n")
        require(version in (b"# v2 git bundle", b"# v3 git bundle"), "Unknown Git bundle header")
        required = []
        while True:
            line = f.readline(65536)
            require(line.endswith(b"\n"), "Malformed Git bundle header")
            if line == b"\n":
                break
            if line.startswith(b"-"):
                required.append(commit_id(line[1:].split(maxsplit=1)[0]))
    require(required == [BASE], "Bundle must require exactly the published baseline commit")
    require(source != BASE, "Expected an incremental source commit")


def check_zip(env, repo, source, archive_path, raw_manifest):
    source_files = tree(env, repo, source, INCLUDE)
    manifest = parse_ledger(raw_manifest)
    require(set(manifest) == set(source_files), "Payload manifest coverage differs from selected Git tree")
    expected_files = {ZIP_ROOT+"/"+name for name in source_files}
    ledger_name = ZIP_ROOT + "/PAYLOAD.sha256"
    expected_dirs = {ZIP_ROOT+"/"}
    for name in expected_files:
        parts = name.split("/")
        expected_dirs.update("/".join(parts[:i])+"/" for i in range(1, len(parts)))
    total = 0
    with zipfile.ZipFile(archive_path) as archive:
        require(archive.comment == source.encode("ascii"), "ZIP source-commit comment mismatch")
        entries = archive.infolist()
        names = [e.filename for e in entries]
        require(len(names) == len(set(names)), "Duplicate ZIP member")
        require(all(i.filename in expected_dirs for i in entries if i.is_dir()), "Unexpected ZIP directory")
        members = {i.filename for i in entries if not i.is_dir()}
        require(members == expected_files | {ledger_name}, "ZIP member set differs from Git")
        require(archive.read(ledger_name) == raw_manifest, "Embedded and downloaded payload manifests differ")
        for path, (_, oid) in source_files.items():
            # ZipFile.read verifies each member's CRC on decompression.
            data = archive.read(ZIP_ROOT+"/"+path)
            require(hash256(data) == manifest[path], f"ZIP member checksum differs at {path}")
            require(data == git(env, repo, "cat-file", "blob", oid), f"ZIP member differs from Git at {path}")
            total += len(data)
        for entry in entries:
            if entry.is_dir():
                require(archive.read(entry) == b"", "ZIP directory contains data")
    return {"verified_source_files": len(source_files), "manifest_rows": len(manifest),
            "verified_source_bytes": total, "zip_entries": len(entries)}


def copy_checked(downloads, destination):
    destination.mkdir(parents=True, exist_ok=True)
    for name in ASSETS:
        target = destination/name
        if target.exists():
            require(target.is_file() and target.read_bytes() == (downloads/name).read_bytes(),
                    f"Refusing to replace a different artifact at {target}")
    for name in ASSETS:
        if not (destination/name).exists():
            with (downloads/name).open("rb") as src, (destination/name).open("xb") as dest:
                shutil.copyfileobj(src, dest)


def verify(packaging_commit, artifact_dir=None):
    start = utc_now()
    packaging = commit_id(packaging_commit.encode("ascii"))
    with tempfile.TemporaryDirectory(prefix="discovery-vi-public-") as tmp:
        work = Path(tmp)
        home, downloads = work/"home", work/"downloads"
        home.mkdir()
        downloads.mkdir()
        env, opener = anonymous_environment(home)
        public, restore = work/"public.git", work/"baseline.git"
        for repo in (public, restore):
            git(env, work, "init", "--quiet", "--bare", repo)
        # The second repository is independent. Only fetch the base there before loading the bundle.
        git(env, public, "fetch", "--quiet", "--no-tags", REPOSITORY, packaging+":refs/heads/packaging")
        require(commit_id(git(env, public, "rev-parse", "refs/heads/packaging")) == packaging,
                "Public Git fetch returned another package")
        artifacts = {}
        for name in ASSETS:
            url = f"{RAW}/{packaging}/{PREFIX}{name}"
            request = urllib.request.Request(url, headers={"User-Agent": "Discovery-VI-Public-Verification/1"})
            with opener.open(request, timeout=90) as response:
                data = response.read()
            require(data == git(env, public, "show", packaging+":"+PREFIX+name),
                    f"Raw download differs from the public packaging commit at {name}")
            (downloads/name).write_bytes(data)
            artifacts[PREFIX+name] = {"public_url": url, "sha256": hash256(data), "bytes": len(data)}
        digests = parse_ledger((downloads/"ASSETS.sha256").read_bytes())
        require(digests == {PREFIX+n: artifacts[PREFIX+n]["sha256"] for n in ASSETS if n != "ASSETS.sha256"},
                "Asset manifest coverage or checksums differ")
        source = commit_id((downloads/"SOURCE_COMMIT").read_bytes())
        require((downloads/"SOURCE_COMMIT").read_bytes() == (source+"\n").encode(), "Malformed source ledger")
        git(env, public, "merge-base", "--is-ancestor", BASE, source)
        git(env, public, "merge-base", "--is-ancestor", source, packaging)
        git(env, restore, "fetch", "--quiet", "--no-tags", REPOSITORY, BASE+":refs/heads/baseline")
        actual = set(git(env, restore, "cat-file", "--batch-all-objects", "--batch-check=%(objectname)").splitlines())
        reachable = set(git(env, restore, "rev-list", "--objects", "--no-object-names", BASE).splitlines())
        require(actual == reachable and source.encode() not in actual, "Restore repository contains nonbaseline objects")
        require(git(env, restore, "for-each-ref", "--format=%(objectname) %(refname)").decode().splitlines()
                == [BASE+" refs/heads/baseline"], "Unexpected initial restoration refs")
        bundle = downloads/BUNDLE
        check_bundle_header(bundle, source)
        heads = git(env, restore, "bundle", "list-heads", bundle).decode().splitlines()
        require(heads == [source+" "+BUNDLE_REF], "Unexpected bundle heads")
        git(env, restore, "bundle", "verify", bundle)
        git(env, restore, "fetch", "--quiet", "--no-tags", bundle, BUNDLE_REF+":refs/heads/restored")
        restored = commit_id(git(env, restore, "rev-parse", "refs/heads/restored^{commit}"))
        source_tree = commit_id(git(env, public, "rev-parse", source+"^{tree}"))
        restored_tree = commit_id(git(env, restore, "rev-parse", "refs/heads/restored^{tree}"))
        require(restored == source and restored_tree == source_tree, "Restoration differs from public source")
        git(env, restore, "fsck", "--strict", "--full", "--no-dangling", restored)
        base_files = tree(env, restore, BASE)
        added_source = verify_baseline(env, restore, base_files, source)
        added_package = verify_baseline(env, public, base_files, packaging)
        zip_checks = check_zip(env, restore, source, downloads/ARCHIVE, (downloads/"PAYLOAD.sha256").read_bytes())
        if artifact_dir is not None:
            copy_checked(downloads, artifact_dir)
        return {"result": "PASS", "started_utc": start, "completed_utc": utc_now(), "public_repository": REPOSITORY,
                "packaging_commit": packaging, "evidence_source_commit": source, "source_tree": source_tree,
                "restored_commit": restored, "restored_tree": restored_tree,
                "baseline_commit": BASE, "bundle_required_commits": [BASE], "bundle_ref": BUNDLE_REF,
                "initial_baseline_objects": len(actual), "unchanged_baseline_files": len(base_files),
                "new_source_paths": added_source, "new_packaging_paths": added_package, "zip": zip_checks,
                "artifacts": artifacts, "retrieval_scope": "Anonymous, read-only public Git and raw files. "
                "Isolated home, no inherited Git configuration, credential helpers, tokens or interactive prompts.",
                "verification_scope": "Checks published byte integrity, complete ZIP payload, incremental restoration "
                "and all baseline blob IDs and modes. Lean replay and scientific priority are separate checks."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packaging_commit", help="Full Git SHA of the commit carrying the release files")
    parser.add_argument("--receipt", type=Path, required=True, help="Write the successful JSON receipt here")
    parser.add_argument("--artifacts", type=Path, help="Retain all five verified raw downloads in this directory")
    args = parser.parse_args()
    report = verify(args.packaging_commit, args.artifacts)
    args.receipt.write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(f"PASS: restored {report['restored_commit']} and verified {report['zip']['verified_source_files']} payload files")


if __name__ == "__main__":
    main()
