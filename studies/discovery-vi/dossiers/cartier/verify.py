"""Replay every Cartier proof from its checksummed sources and the public verifier."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--baseline',type=Path,required=True,help='Public studies/governed-discovery directory')
    ap.add_argument('--project',type=Path,required=True,help='Prepared pinned mathlib dependency checkout')
    args=ap.parse_args()
    sources={'verify.py':args.baseline/'verify.py','dependencies/pins.json':args.baseline/'dependencies/pins.json'}
    sources.update({'lean/'+p.name:p for p in ROOT.glob('*.lean')})
    lock=json.loads((ROOT/'verification'/'inputs.json').read_text())
    if {k:hashlib.sha256(v.read_bytes()).hexdigest() for k,v in sources.items()}!=lock:
        raise ValueError('The staged sources differ from the verified input lock')
    with tempfile.TemporaryDirectory(prefix='generic-cartier-') as tmp:
        stage=Path(tmp)
        for key,src in sources.items():
            dst=stage/key
            dst.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(src,dst)
        subprocess.run([sys.executable,'-I',stage/'verify.py','--project',args.project.resolve()],check=True)

if __name__=='__main__':
    main()
