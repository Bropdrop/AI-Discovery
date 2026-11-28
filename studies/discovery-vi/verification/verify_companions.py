"""Replay frozen Discovery VI non-Lean evidence, including the previously blinded holdout."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from time import perf_counter

MANIFEST_COLLECTION = "10206dd4b39ca815e0fd4b990ff3ab8ea5812ff3033cc72807fb0506c9294eca"
GATE_LEDGER = "fd1e265065165370f6ba32b413153fa2a6b07d1448a268d6f4e3513f86f5aa79"
FOLDERS = ("blind", "dossiers", "gates")
MATH_RUNS = (
    ("Cartier", "dossiers/cartier/check_cartier.py", "dossiers/cartier/verification/finite-check.txt"),
    ("finite drivers", "dossiers/finiteness/tests/check_finite.py",
     "dossiers/finiteness/verification/independent-tests.txt"),
    ("no holes", "dossiers/no-holes/tests/check_examples.py", "dossiers/no-holes/verification/examples.txt"),
    ("prefix", "dossiers/prefix/verification/examples.py", "dossiers/prefix/verification/examples.txt"),
    ("dyadic", "dossiers/valuations/tests/check_dyadic.py", "dossiers/valuations/verification/independent-tests.txt"),
    ("values", "dossiers/values/check_values.py", "dossiers/values/verification/canonical-grid.txt"),
    ("reflected", "blind/operator/research/check.py", "blind/operator/research/numeric-check.txt"),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def map_digest(data):
    raw = json.dumps(data, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return digest(raw)


def source_files(study):
    files = []
    for folder in FOLDERS:
        for path in sorted((study/folder).rglob("*")):
            rel = path.relative_to(study)
            if not path.is_file() or "__pycache__" in rel.parts or rel.parts[:2] == ("gates", "release"):
                continue
            files.append(rel)
    files.extend(Path("lean")/p.name for p in (study/"blind/operator/research/lean").glob("*.lean"))
    files.extend(p.relative_to(study) for p in (study/"classification").glob("*.py"))
    files.extend(Path("classification/decision-audit")/p for p in ("audit.py", "results.json"))
    files.extend(Path("verification")/p for p in ("verify_companions.py", "replay_blind_companion.py"))
    return sorted(files)


def snapshot(study):
    return {p.as_posix(): digest((study/p).read_bytes()) for p in source_files(study)}


def verify_manifests(study, inputs):
    manifests = {n: h for n, h in inputs.items() if n.endswith(("SHA256SUMS", ".sha256"))}
    require(map_digest(manifests) == MANIFEST_COLLECTION, "Frozen dossier manifest collection changed")
    rows = 0
    for name, checksum in sorted(manifests.items()):
        file = study/name
        base = file.parent.parent if file.parent.name in ("verification", "manifests") else file.parent
        seen = set()
        for line in file.read_text(encoding="utf-8").splitlines():
            match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
            require(match, f"Malformed manifest line in {name}")
            expected, text = match.groups()
            relative = Path(text)
            require(not relative.is_absolute() and ".." not in relative.parts and relative not in seen,
                    f"Non-local or duplicate manifest path in {name}: {text}")
            seen.add(relative)
            key = (base/relative).relative_to(study).as_posix()
            require(inputs.get(key) == expected, f"Manifest mismatch in {name}: {text}")
        rows += len(seen)
        print(f"  {len(seen):3}  {checksum}  {name}", flush=True)
    print(f"Verified {len(manifests)} manifests and {rows} rows; collection SHA-256 {map_digest(manifests)}",
          flush=True)


def run(study, script, *args, timeout=60):
    path = study/script
    start = perf_counter()
    proc = subprocess.run([sys.executable, "-E", "-s", "-B", path.name, *args], cwd=path.parent,
                          capture_output=True, text=True, encoding="utf-8", timeout=timeout,
                          env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1", "PYTHONOPTIMIZE": ""})
    if proc.returncode:
        raise ValueError(f"{script} failed ({proc.returncode}):\n{proc.stderr[-2500:]}\n{proc.stdout[-1200:]}")
    return proc.stdout, proc.stderr, perf_counter()-start


def replay_numerics(study):
    for name, script, witness in MATH_RUNS:
        output, _, seconds = run(study, script)
        expected = (study/witness).read_text(encoding="utf-8")
        require(output == expected, f"Replayed {name} differs from its archived numerical evidence")
        lines = output.splitlines()
        summary = next((line for line in lines if line.startswith("PASS")), lines[0])
        print(f"{name} ({seconds:.2f}s), SHA-256 {digest(output.encode())}: {summary}", flush=True)
    output, _, seconds = run(study, "classification/test_observable_classes.py")
    require(output.splitlines()[-1] == "PASS", "Canonical-support tests did not reach their success footer")
    print(f"Canonical classes ({seconds:.2f}s): {'; '.join(output.strip().splitlines())}", flush=True)


def replay_gates(study):
    for label, script, minimum in (("qualification gates", "gates/test_gates.py", 28),
                                   ("blind input adapter", "blind/operator/bench/test_blind.py", 6)):
        output, errors, seconds = run(study, script)
        report = output+errors
        match = re.search(r"^Ran (\d+) tests? in ", report, re.MULTILINE)
        require(match and int(match.group(1)) >= minimum and report.strip().endswith("OK"),
                f"{label} unit tests did not run")
        print(f"{label}: {match.group(1)} unit tests passed ({seconds:.2f}s)", flush=True)
    out, _, _ = run(study, "gates/validate.py", "example-claims.json", "evidence-ledger.json",
                    "--trusted-sha256", GATE_LEDGER)
    expected = json.loads((study/"gates/example-evaluation.json").read_text())
    require(json.loads(out) == expected, "Gate outcomes differ from pinned evaluation")
    print(f"Pinned gate ledger {GATE_LEDGER}: {len(expected)} recorded claim outcomes reproduced", flush=True)


def replay_decision_audit(study):
    core = study/"classification"
    archived = json.loads((core/"decision-audit/results.json").read_text())
    output, _, seconds = run(study, "classification/decision-audit/audit.py",
                             "--source", str(core/"repunit_decision.py"))
    actual = json.loads(output)
    compare = ("counts", "max_pumped_index", "max_states", "max_visited_product", "max_witness_index",
               "negative_reasons", "source_sha256", "status")
    for key in compare:
        require(actual[key] == archived[key], f"Decision audit differs from its frozen {key}")
    require(actual["status"] == "PASS" and set(actual["stages"]) == set(archived["stages"]),
            "Decision audit coverage differs")
    print(f"Decision audit: {len(actual['stages'])} stages ({seconds:.2f}s), program {actual['source_sha256']}",
          flush=True)
    print("  Counts "+json.dumps(actual["counts"], sort_keys=True), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--study", type=Path, default=Path(__file__).resolve().parents[1])
    opts = parser.parse_args()
    study = opts.study.resolve()
    start = perf_counter()
    print(datetime.now(timezone.utc).isoformat(timespec="seconds"), flush=True)
    print(f"Python {platform.python_version()}, {platform.system()} {platform.machine()}; standard library. "
          "Numerical and gate subprocesses run serially with a 60-second timeout per suite. "
          "Blind replay has a 180-second wall limit; original host resource receipts are hash-checked.", flush=True)
    before = snapshot(study)
    before_id = map_digest(before)
    print(f"Captured {len(before)} input files, SHA-256 {before_id}", flush=True)
    try:
        verify_manifests(study, before)
        with tempfile.TemporaryDirectory(prefix="discovery-vi-companions-") as tmp:
            copy = Path(tmp)/"study"
            for name in before:
                new = copy/name
                new.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(study/name, new)
            require(snapshot(copy) == before, "Temporary evidence copy differs from the originals")
            replay_gates(copy)
            replay_numerics(copy)
            replay_decision_audit(copy)
            result, _, seconds = run(copy, "verification/replay_blind_companion.py",
                                     "--study", str(copy), "--run", tmp, timeout=180)
            print(f"Blinded benchmark ({seconds:.2f}s):\n{result.rstrip()}", flush=True)
            require(snapshot(copy) == before, "A replay modified the copied evidence")
    finally:
        require(snapshot(study) == before, "Frozen inputs changed during replay")
        print(f"Original inputs after replay: {len(before)} files, SHA-256 {before_id}", flush=True)
    print(f"PASS | frozen companions replayed from a temporary copy in {perf_counter()-start:.2f}s. "
          "This run covers Python computations and stored manifests. Lean qualification and "
          "the release claim registry have their own verifiers.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.TimeoutExpired) as exc:
        raise SystemExit(f"FAILED: {exc}") from exc
