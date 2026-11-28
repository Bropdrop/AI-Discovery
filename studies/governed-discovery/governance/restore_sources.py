"""Restore the exact ten public Git revisions pinned for verification."""
import argparse
import json
import subprocess
from pathlib import Path

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="New or empty directory for the checkouts")
    target = parser.parse_args().destination.resolve()
    target.mkdir(parents=True, exist_ok=True)
    if any(target.iterdir()):
        parser.error("The restore directory must be empty")
    root = Path(__file__).resolve().parents[1]
    pins = json.loads((root / "dependencies/pins.json").read_text())
    project = target / "formal-conjectures"
    for pin in pins:
        checkout = project if pin["name"] == "formal-conjectures" else project / ".lake/packages" / pin["name"]
        subprocess.run(["git", "init", "-q", str(checkout)], check=True)
        def git(*args):
            subprocess.run(["git", "-C", str(checkout), *args], check=True)
        git("remote", "add", "origin", pin["url"])
        git("fetch", "--quiet", "--depth=1", "origin", pin["commit"])
        git("checkout", "--quiet", "--detach", pin["commit"])
        head = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
        if head != pin["commit"]:
            raise RuntimeError(f"Unexpected revision for {pin['name']}")
        print(pin["name"], head, flush=True)

if __name__ == "__main__":
    main()
