"""Compare all canonical project Lean inputs with the exact anonymous-checkout revision."""
import hashlib
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
QUALIFIED = "5ee724499f09306c29fbd61203ee6246d9423a4c"
SOURCE_DIRS = ("studies/governed-discovery/lean", "studies/discovery-iv/lean",
               "studies/discovery-v/lean", "studies/discovery-v/catalog/lean",
               "studies/discovery-v/catalog/generated")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


if __name__ == "__main__":
    old = set(git("ls-tree", "-r", "--name-only", QUALIFIED, "--", *SOURCE_DIRS).decode().splitlines())
    old = {s for s in old if s.endswith(".lean")}
    now = {p.relative_to(ROOT).as_posix() for folder in SOURCE_DIRS for p in (ROOT/folder).rglob("*.lean")}
    if old != now:
        raise ValueError("Project Lean source layout differs from qualified checkout")
    for path in sorted(old):
        if hashlib.sha256(git("show", QUALIFIED+":"+path)).digest() != hashlib.sha256((ROOT/path).read_bytes()).digest():
            raise ValueError("Changed Lean source: "+path)
    print(f"PASS {len(old)} files match the anonymous revision, including the short generated samples.")
