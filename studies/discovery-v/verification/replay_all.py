"""Compile the public baseline and the new modules together, audit axioms, and replay."""
import argparse
import importlib.util
import shutil
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]/"governed-discovery"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, required=True, help="Pinned formal-conjectures checkout")
    parser.add_argument("--build-dependencies", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="wolfpack-discovery-v-") as dest:
        root = Path(dest)
        proofs = root/"lean"
        proofs.mkdir()
        catalog = HERE.parent / "catalog"
        for source in (BASE/"lean", HERE.parents[1]/"discovery-iv"/"lean", HERE.parent/"lean",
                       catalog/"lean", catalog/"generated"):
            for file in sorted(source.glob("*.lean")):
                # The published short sample is checked by the catalog verifier.
                # The complete, identically named generated module supersedes it here.
                if source == catalog/"lean" and (catalog/"generated"/file.name).is_file():
                    continue
                target = proofs/file.name
                if target.exists():
                    raise ValueError("Conflicting module name: "+file.name)
                shutil.copyfile(file,target)
        shutil.copytree(BASE/"dependencies",root/"dependencies")
        shutil.copyfile(BASE/"verify.py",root/"verify.py")
        spec = importlib.util.spec_from_file_location("pinned_verifier",root/"verify.py")
        verifier = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(verifier)
        sys.argv = [str(root/"verify.py"),"--project",str(args.project.resolve())]
        if args.build_dependencies:
            sys.argv.append("--build-dependencies")
        verifier.main()

if __name__ == "__main__":
    main()
