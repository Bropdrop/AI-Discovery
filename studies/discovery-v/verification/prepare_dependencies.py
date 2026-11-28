"""Materialize the published Git pins into a new directory or verify an existing pinned checkout."""
import argparse
import json
import subprocess
from pathlib import Path

DEPENDENCIES = Path(__file__).resolve().parents[2] / "governed-discovery/dependencies"


def prepare(root):
    pins = json.loads((DEPENDENCIES / "pins.json").read_text())
    for pin in pins:
        path = root if pin["name"] == "formal-conjectures" else root / ".lake/packages" / pin["name"]
        if not path.exists():
            path.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["git", "clone", "--quiet", "--no-checkout", pin["url"], str(path)], check=True)
            subprocess.run(["git", "-C", str(path), "checkout", "--quiet", "--detach", pin["commit"]], check=True)
        sha = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
        if sha != pin["commit"]:
            raise ValueError(f"{path}: expected {pin['commit']}, found {sha}")
        print(pin["name"], sha)
    for name in ("lake-manifest.json", "lean-toolchain"):
        if (root / name).read_bytes() != (DEPENDENCIES / name).read_bytes():
            raise ValueError(f"Dependency project differs from the published {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    prepare(parser.parse_args().directory.resolve())
