"""Replay blind predictions, commitments, both scorers, and certificate source copies."""
import argparse
from collections import Counter
from hashlib import sha256
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

INPUTS = "e66891001de643ef5ae2181cce086141c04c29ce3eea8e4180eaafe8e9743e0b"
PROTOCOL = "45f5c82782d78d41e74e433d3e17b4cce4c4bb63db9f9428cf09485812b7c5d6"
FREEZE = "7f732a615a26edb99f0d39988707f2f8f3424d1d97f71d3d820187717ed2849b"
GRID = "65b34e12867bb174bd5b5ee97bc1d075a881910bc5d59e1707dc43a08202b2fc"
ASSIGNED = "d6aab879c7d4372728fb45a17f98103f333aaf32a8d83986246ddca4667b9bf4"
GOLD = "430fa11165d8d7ac0d1600d56cadc55405789164abcf8518636feb2deca53ccb"

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def check(condition, message):
    if not condition:
        raise ValueError(message)

def expect(path, expected):
    check(digest(path) == expected, f"SHA-256 mismatch for {path}")

def read(path):
    return json.loads(path.read_bytes())

def write(path, data):
    path.write_bytes((json.dumps(data, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode())

def copy_file(source, destination):
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, destination)

def manifest(base, filename):
    entries = {}
    for line in filename.read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        path = Path(name)
        check(not path.is_absolute() and ".." not in path.parts and name not in entries,
              f"Invalid manifest path {name}")
        expect(base / path, expected)
        entries[name] = expected
    return entries

def execute(script, *arguments, cwd):
    completed = subprocess.run(
        [sys.executable, "-B", "-E", "-s", "-X", "utf8", str(script), *map(str, arguments)],
        cwd=cwd, stdin=subprocess.DEVNULL, capture_output=True, timeout=180)
    check(completed.returncode == 0,
          f"{script.name} exited {completed.returncode}: {completed.stderr.decode(errors='replace')}")
    return completed

def generated_bytes(path):
    """Use the release LF convention for newly generated, native-text outputs."""
    data = path.read_bytes()
    return data.replace(b"\r\n", b"\n") if os.linesep == "\r\n" else data

def grid_predictions(ids, hashes, raw):
    """Independent implementation of the frozen consensus and abstention rules."""
    models = list(itertools.product(("fuss", "shifted"), (2, 3, 4, 5, 7, 8), (2, 3, 4, 5, 8, 9)))
    by_id = {record["id"]: record for record in raw}
    check(len(raw) == len(by_id) and set(by_id) <= set(ids), "Duplicate or unknown scanner record")
    predictions = []
    for sid in ids:
        hashed = hashes[f"seq/{sid[:4]}/{sid}.seq"]
        record = by_id.get(sid, {"forms": [], "sha256": hashed})
        check(record["sha256"] == hashed, f"Changed record {sid}")
        forms = record["forms"]
        evidence = {("qualified" if item["qualified_wording"] else
                     "name" if item["field"] == "%N" else "formula")
                    for form in forms for item in form["evidence"]}
        scope = next((key for key in ("name", "formula", "qualified") if key in evidence), "none")
        tables = [{tuple(model[:3]): model[3] for model in form["models"]} for form in forms]
        check(all(len(form["models"]) == len(models) and set(table) == set(models)
                  for form, table in zip(forms, tables)), f"Unexpected model grid for {sid}")
        grid = []
        for key in models:
            verdict, witness = "abstain", None
            if tables:
                witness = tables[0][key]
                verdict = "equal" if witness is None else "different"
                if any(table[key] != witness for table in tables):
                    verdict, witness = "ambiguous", None
            grid.append([*key, verdict, witness])
        predictions.append(dict(id=sid, record_sha256=hashed, forms=len(forms),
                                source_scope=scope, grid=grid))
    return predictions

def project(predictions, targets):
    records = {row["id"]: row for row in predictions}
    assigned = []
    for target in sorted(targets, key=lambda t: t["id"]):
        row = records[target["id"]]
        key = [target["kind"], target["d"], target["m"]]
        [match] = [entry for entry in row["grid"] if entry[:3] == key]
        assigned.append(dict(id=row["id"], kind=key[0], arity=key[1], modulus=key[2],
                             prediction=match[3], witness=match[4], source_scope=row["source_scope"]))
    return assigned

def verify_blind(study, run):
    """Write only to run/blind-companion; return the reproducible scoring summary."""
    study, run = Path(study).resolve(), Path(run).resolve()
    root = run / "blind-companion"
    check(not root.is_relative_to(study), "Use a workspace outside the study")
    root.mkdir(parents=True, exist_ok=False)
    blind = study / "blind"
    operator = blind / "operator"
    sandbox = root / "operator"
    inputs = sandbox / "inputs"
    sealed = operator / "heldout"
    replay = sandbox / "heldout"
    replay.mkdir(parents=True)
    expect(operator / "manifests/protocol.sha256", PROTOCOL)
    manifest(operator, operator / "manifests/protocol.sha256")
    for filename in manifest(operator, operator / "manifests/engine.sha256"):
        copy_file(operator / filename, sandbox / filename)

    # Until the two predictions are committed, only public inputs and the scanner
    # are staged. No scorer or answer key is copied into the working directory.
    published = operator / "inputs"
    expect(published / "INPUTS.sha256", INPUTS)
    hashes = manifest(published, published / "INPUTS.sha256")
    for name in hashes:
        copy_file(published / name, inputs / name)
    catalog = read(inputs / "catalog.json")
    ids = sorted(row[0].removeprefix("oeis-").upper() for row in catalog["rows"])
    targets = read(inputs / "targets.json")
    check(ids == sorted({t["id"] for t in targets}) and len(ids) == len(targets),
          "Catalog and preassigned target IDs do not match")
    input_hashes = {name: value for name, value in hashes.items() if name != "targets.json"}
    write(replay / "inputs.json", input_hashes)
    for index in (1, 2, 3):
        folder = replay / f"run-{index}"
        folder.mkdir()
        child = execute(sandbox / "frozen/discover.py", inputs / "catalog.json", inputs / "seq",
                        folder, cwd=folder)
        (folder / "stdout.txt").write_bytes(child.stdout)
        (folder / "stderr.txt").write_bytes(child.stderr)
        for name in ("ledger.json", "summary.json", "stdout.txt", "stderr.txt"):
            artifact = folder / name
            if os.linesep == "\r\n":
                artifact.write_bytes(generated_bytes(artifact))
            check(artifact.read_bytes() == (sealed / folder.name / name).read_bytes(),
                  f"Run {index} failed to reproduce {name}")
    for name, value in hashes.items():
        expect(inputs / name, value)
    raw = replay / "run-1/ledger.json"
    predictions = grid_predictions(ids, input_hashes, read(raw))
    write(replay / "predictions.json", predictions)
    write(replay / "assigned-predictions.json", project(predictions, targets))
    expect(replay / "predictions.json", GRID)
    expect(replay / "assigned-predictions.json", ASSIGNED)
    expect(sealed / "predictions.json", GRID)
    expect(sealed / "assigned-predictions.json", ASSIGNED)
    expect(sealed / "freeze.json", FREEZE)
    # Resource measurements are properties of the original host and run.
    # Verify their archived digest separately from the deterministic replay.
    archived = read(sealed / "freeze.json")
    expect(sealed / "resources.json", archived.pop("resources_sha256"))
    states = Counter(cell[3] for row in predictions for cell in row["grid"])
    lock = dict(input_manifest_sha256=digest(replay / "inputs.json"), records=len(predictions),
                possible_decisions=sum(states.values()), prediction_counts=states,
                predictions_sha256=GRID, raw_ledger_sha256=digest(raw),
                raw_summary_sha256=digest(raw.parent / "summary.json"))
    check(archived == lock, "Deterministic freeze fields differ")
    write(root / "replayed-commitments.json", dict(lock, assigned_sha256=ASSIGNED))

    # Both scoring programs read the replayed predictions. Stage their separate
    # committed copies of the gold only after the prediction checks above.
    evaluation = sandbox / "evaluation"
    expect(operator / "evaluation/gold.json", GOLD)
    copy_file(operator / "evaluation/gold.json", evaluation / "gold.json")
    copy_file(operator / "bench/score.py", sandbox / "bench/score.py")
    execute(sandbox / "bench/score.py", cwd=sandbox)
    for name in ("case-verdicts.json", "score.json"):
        if os.linesep == "\r\n":
            (evaluation / name).write_bytes(generated_bytes(evaluation / name))
        check((evaluation / name).read_bytes() == (operator / "evaluation" / name).read_bytes(),
              f"Operator rescore differs at {name}")
    curator = root / "curator"
    copy_file(blind / "curator/score.py", curator / "score.py")
    expect(blind / "curator/private/gold.json", GOLD)
    copy_file(blind / "curator/private/gold.json", curator / "private/gold.json")
    public = blind / "curator/public"
    expect(public / "INPUTS.sha256", INPUTS)
    for name in manifest(public, public / "INPUTS.sha256"):
        copy_file(public / name, curator / "public" / name)
    copy_file(public / "INPUTS.sha256", curator / "public/INPUTS.sha256")
    execute(curator / "score.py", replay, "--output", curator / "results", cwd=curator)
    result = curator / "results/scoring.json"
    if os.linesep == "\r\n":
        result.write_bytes(generated_bytes(result))
    check(result.read_bytes() == (blind / "curator/results/scoring.json").read_bytes(),
          "Curator rescore differs")
    proof_hashes = read(operator / "assignment-proof/generated-hashes.json")
    for directory in (operator / "assignment-proof/generated", blind / "generated"):
        check(set(proof_hashes) == {p.name for p in directory.glob("*.lean")}, "Proof file set differs")
        for name, expected in proof_hashes.items():
            expect(directory / name, expected)
    reflected = sorted((operator / "research/lean").glob("*.lean"))
    check(len(reflected) == 4, "Reflected-source module set differs")
    for source in reflected:
        expect(study / "lean" / source.name, digest(source))
    summary = dict(scanner_runs=3, input_records=len(ids), grid_comparisons=sum(states.values()),
                   assigned_comparisons=len(targets), predictions_sha256=GRID, assigned_sha256=ASSIGNED,
                   operator_score_sha256=digest(evaluation / "score.json"), curator_score_sha256=digest(result),
                   certificate_source_copies=len(proof_hashes), reflected_source_copies=len(reflected),
                   curator_totals=read(result)["totals"])
    write(root / "summary.json", summary)
    return summary

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--study", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--run", type=Path, required=True, help="external working directory")
    options = parser.parse_args()
    print(json.dumps(verify_blind(options.study, options.run), sort_keys=True, indent=2))
