#!/usr/bin/env python3
"""Run the unchanged replay workflow and record its wall time and peak RSS."""
import argparse
import json
import os
from pathlib import Path
import resource
import subprocess
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("kit", type=Path)
parser.add_argument("log", type=Path)
parser.add_argument("--lean-bin", type=Path)
args = parser.parse_args()
env = os.environ.copy()
if args.lean_bin:
    env["PATH"] = str(args.lean_bin.resolve()) + os.pathsep + env.get("PATH", "")
started = time.monotonic()
with args.log.open("w") as output:
    result = subprocess.run(["bash", str(Path(__file__).with_name("replay.sh")),
                             str(args.kit.resolve())],
                            stdout=output, stderr=subprocess.STDOUT, env=env)
    stats = {
        "exit": result.returncode,
        "seconds": round(time.monotonic() - started, 3),
        "max_rss_kib": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
    }
    output.write("\nRESOURCE_STATUS " + json.dumps(stats, sort_keys=True) + "\n")
print(json.dumps(stats, sort_keys=True))
raise SystemExit(result.returncode)
