#!/usr/bin/env python3
"""Replay the exact computational claims in this research checkpoint.

Python 3.10+ and a C++17 compiler are required. No third-party Python package
is needed. Numerical optimization is not part of this verification.
"""
import argparse
from collections import Counter
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
WITNESS = [(3, 0), (5, 0), (7, 0), (9, 1), (15, 2), (21, 2),
           (27, 4), (35, 1), (45, 7), (63, 5), (105, 8), (135, 13),
           (189, 76), (315, 11), (945, 16)]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def run_json(command):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    result = subprocess.run(command, cwd=ROOT, env=env, text=True,
                            capture_output=True, timeout=60, check=True)
    return json.loads(result.stdout)


def coverage(classes):
    counts = [sum(n % d == a for d, a in classes) for n in range(945)]
    return sum(c > 0 for c in counts), dict(sorted(Counter(counts).items()))


def check_search(result, target):
    require(result["period"] == 945, "wrong search period")
    require(not result["timed_out"], "incomplete search")
    require(result["visited_nodes"] > 0, "empty search")
    if target == 754:
        require(result["certified"], "upper bound 754 did not certify")
    else:
        require(not result["certified"], "negative control wrongly certified")
        classes = [(3, 0), (5, 0), (7, 0)] + [
            tuple(pair) for pair in result["counterexample_to_target"]]
        require(len(classes) == 15, "incomplete negative-control witness")
        require(len({d for d, a in classes}) == 15, "repeated witness modulus")
        require(all(d > 1 and 945 % d == 0 and 0 <= a < d
                    for d, a in classes), "inadmissible witness")
        require(coverage(classes)[0] > target, "invalid negative control")


def verify():
    repunit = run_json([sys.executable, "theory/check_repunit_barrier.py"])
    require(repunit["status"] == "PASS", "repunit certificate failed")
    python_runs = []
    for target in (754, 753):
        result = run_json([sys.executable, "computation/coverage_exact_945.py",
                           "--target", str(target), "--seconds", "45"])
        check_search(result, target)
        python_runs.append(result)

    compiler = shutil.which("g++") or shutil.which("clang++")
    require(compiler is not None, "a C++17 compiler is required")
    cpp_runs = []
    with tempfile.TemporaryDirectory(prefix="erdos7_verify_") as temporary:
        executable = str(Path(temporary) / "verify_945")
        subprocess.run([compiler, "-O2", "-std=c++17",
                        str(ROOT / "computation/verify_945.cpp"),
                        "-o", executable], check=True, capture_output=True,
                       text=True, timeout=60)
        for target in (754, 753):
            result = run_json([executable, str(target)])
            check_search(result, target)
            require(result["verified_witness_coverage"] == 754,
                    "C++ witness check failed")
            cpp_runs.append(result)

    witness_coverage, histogram = coverage(WITNESS)
    require(witness_coverage == 754, "matching lower bound failed")
    require(histogram[0] == 191, "wrong number of uncovered residues")

    shearer = run_json([sys.executable, "computation/support_shearer.py"])
    certificates = shearer["certificates"]
    for certificate in certificates:
        primes = certificate["primes"]
        entries = certificate["subset_Q"]
        require(len(entries) == 2 ** len(primes), "missing polynomial checks")
        positive = all(Fraction(entry["Q"]) > 0 for entry in entries)
        require(positive == certificate["all_Q_strictly_positive"],
                "incorrect positivity flag")
        if len(primes) == 5 and primes[-1] >= 23:
            p = primes[-1]
            require(positive, "expected five-prime positivity failed")
            require(Fraction(certificate["uncovered_density_lower_bound"])
                    == Fraction(15 * p - 311, 480 * (p - 1)),
                    "parameterized density formula mismatch")
        if primes == [3, 5, 7, 11]:
            require(Fraction(certificate["uncovered_density_lower_bound"])
                    == Fraction(1, 32), "four-prime bound mismatch")

    checked_files = ["verify_all.py", "theory/check_repunit_barrier.py",
                     "theory/repunit_barrier_2_4_8.json",
                     "computation/coverage_exact_945.py",
                     "computation/fiber_caps.py", "computation/verify_945.cpp",
                     "computation/support_shearer.py"]
    return {
        "status": "PASS",
        "scope": "Exact finite computations and rational certificates; no Lean proof, no solution of Erdős #7, no novelty claim.",
        "python_version": sys.version.split()[0],
        "repunit_certificate": repunit,
        "coverage_945": {"exact_maximum": witness_coverage,
                         "minimum_uncovered": histogram[0],
                         "witness": WITNESS,
                         "witness_multiplicity_histogram": histogram,
                         "python_runs": python_runs, "cpp_runs": cpp_runs},
        "shearer_checks": [{key: value for key, value in certificate.items()
                             if key != "subset_Q"}
                            for certificate in certificates],
        "source_sha256": {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                          for name in checked_files},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path,
                        help="also write the complete replay report to this path")
    args = parser.parse_args()
    report = json.dumps(verify(), indent=2) + "\n"
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(report)
    print(report, end="")
