"""Export complete and focused source ZIPs plus a self-contained Git bundle at a specified commit."""
import argparse
import hashlib
import subprocess
import tempfile
from pathlib import Path

VERSION = "v0.3.0-rc.1"
BRANCH = "research/governed-discovery-v0.3.0-rc.1"
RELEASE = "releases/" + VERSION
FOCUSED = (
    "DISCOVERY-V.md", "registry/claims.json", "registry/discovery-iv.json", "registry/discovery-v.json", "registry/validate_v.py",
    "publications/a186997-residuals", "publications/weighted-repunit-support",
    "studies/discovery-v", "studies/governed-discovery/dependencies",
    "studies/governed-discovery/lean", "studies/governed-discovery/verify.py",
    "studies/discovery-iv/lean", RELEASE + "/README.md", RELEASE + "/LIGHTWEIGHT.sha256",
)


def git(cwd, *args, **kw):
    return subprocess.run(["git", *map(str, args)], cwd=cwd, check=True, **kw)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def build(repo, commit, output):
    sha = git(repo, "rev-parse", "--verify", commit+"^{commit}", capture_output=True,
              text=True).stdout.strip()
    output.mkdir(parents=True, exist_ok=True)
    files = []
    for label, selection in (("AI-Discovery", ()), ("Discovery-V-Evidence", FOCUSED)):
        path = output / f"{label}-{VERSION}.zip"
        if path.exists():
            raise FileExistsError(path)
        git(repo, "archive", "--format=zip", "--prefix="+label+"-"+VERSION+"/",
            "--output="+str(path), sha, *selection)
        files.append(path)
    target = output / f"AI-Discovery-{VERSION}.bundle"
    if target.exists():
        raise FileExistsError(target)
    with tempfile.TemporaryDirectory(prefix="discovery-bundle-") as d:
        bare = Path(d)/"source.git"
        git(repo, "clone", "--quiet", "--bare", "--shared", "--no-tags", str(repo), bare)
        git(bare, "update-ref", "refs/heads/"+BRANCH, sha)
        git(bare, "-c", "pack.threads=1", "bundle", "create", target, "refs/heads/"+BRANCH)
        git(bare, "bundle", "verify", target)
    files.append(target)
    for path in files:
        print(f"{digest(path)}  {RELEASE}/{path.name}")
    return files


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--source", required=True, help="The evidence source commit from SOURCE_COMMIT")
    ap.add_argument("--output", required=True, type=Path, help="New or empty artifact directory")
    args = ap.parse_args()
    repository = Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],text=True).strip())
    build(repository,args.source,args.output.resolve())
