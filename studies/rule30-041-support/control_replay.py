#!/usr/bin/env python3
"""Independent exact finite replays of the preserved RULE30 controls.

This standard-library script changes no source or evidence file.  It reads
witness data from the preserved Lean sources, checks every relevant local
transition, and prints JSON.  Universal theorems are identified separately;
finite numerical checks and archived verifier reports are not fresh Lean
replays of those universal statements.
"""
from __future__ import annotations

import ast
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
STUDIES = ROOT / "studies"
BASELINE = "1be8097d1fc3e556f336d75e509a437d59b9f74a"
SOURCES = {
    "rule30-033/RayEther.lean": ["RayEther.update", "RayEther.exact_period"],
    "rule30-034/EtherFork.lean": ["EtherFork.control", "EtherFork.masked"],
    "rule30-034/DeepShadow.lean": ["DeepShadow.retained"],
    "rule30-034/Geometry.lean": ["Geometry.compensated"],
    "rule30-034/ProbeKernel.lean": ["ProbeKernel.kernel"],
    "rule30-034/Front150.lean": ["Front150.recursion", "Front150.punctured"],
    "rule30-036/EastLanguage.lean": ["EastLanguage.language"],
    "rule30-036/Infinite.lean": ["EastInfinite.admitted", "EastInfinite.trace", "EastInfinite.halfplane", "EastInfinite.nonlocking"],
    "rule30-039/StripLiftWitness.lean": ["StripLiftWitness.alternating_lifts", "StripLiftWitness.alternating_resists"],
    "rule30-039/strip_controls.py": [],
    "rule30-040/overlap/JointTimingControls.lean": ["JointTimingControls.singleton_squares", "JointTimingControls.rule150_squares"],
    "rule30-040/recurrence/PeriodTenControl.lean": ["PeriodTenControl.orbit", "PeriodTenControl.alternating", "PeriodTenControl.consecutive"],
}


def source(relative):
    return (STUDIES / relative).read_text()


def lean_list(relative, name):
    match = re.search(r"(?:private )?def " + re.escape(name) + r"\b[^\n]*:=\s*(\[[\s\S]*?\])", source(relative))
    assert match, (relative, name)
    return ast.literal_eval(match.group(1))


def rule(a, b, c):
    return a ^ (b | c)


def finite_step(row, linear=False):
    if not row:
        return set()
    lo, hi = min(row) - 1, max(row) + 1
    if linear:
        return {x for x in range(lo, hi + 1) if ((x - 1 in row) ^ (x in row) ^ (x + 1 in row))}
    return {x for x in range(lo, hi + 1) if rule(x - 1 in row, x in row, x + 1 in row)}


def trajectory(row, horizon, linear=False):
    rows = [set(row)]
    for _ in range(horizon):
        rows.append(finite_step(rows[-1], linear))
    return rows


def source_audit():
    result = {}
    for relative, names in SOURCES.items():
        data = (STUDIES / relative).read_bytes()
        committed = subprocess.check_output(["git", "show", BASELINE + ":studies/" + relative], cwd=ROOT)
        assert data == committed, "Preserved source differs from baseline: " + relative
        result[relative] = {
            "sha256": hashlib.sha256(data).hexdigest(),
            "baseline_bytes_identical": True,
            "theorems": ["Rule30Submission." + name for name in names],
        }
    return result


def archived_audit():
    wanted = {"Rule30Submission." + n for names in SOURCES.values() for n in names}
    result = {}
    for study in ("rule30-033", "rule30-034", "rule30-036", "rule30-039", "rule30-040/overlap", "rule30-040/recurrence"):
        for run in ("current", "independent"):
            path = STUDIES / study / "evidence" / (run + ".log")
            text = path.read_text()
            records = []
            for line in text.splitlines():
                if line.startswith('{"claim":'):
                    records.append(json.loads(line))
            found = []
            for record in records:
                for headline in record.get("headlines", []):
                    if headline["name"] in wanted:
                        assert headline["ok"] and headline["found"] and headline["typeMatches"]
                        assert record["verdict"] == "pass" and record["replay"]["ok"]
                        found.append({k: headline[k] for k in ("name", "axioms", "ok")})
            if found:
                assert "Standalone kernel replay passed." in text
                audits = [line for line in text.splitlines() if "local declarations passed transitive axiom audit" in line]
                assert audits
                result[str(path.relative_to(STUDIES))] = {
                    "status": "archived evidence inspected; not a fresh replay",
                    "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
                    "headlines": found,
                    "transitive_audit": audits[-1],
                }
    covered = {h["name"] for entry in result.values() for h in entry["headlines"]}
    assert wanted <= covered, sorted(wanted - covered)
    return result


def period36():
    table = lean_list("rule30-033/RayEther.lean", "table")
    assert len(table) == 36

    def field(t, x):
        return table[(-(x + t)) % 36] >> (t % 3) & 1

    for t in range(36):
        for x in range(36):
            assert field(t + 1, x) == rule(field(t, x - 1), field(t, x), field(t, x + 1))
            assert field(t + 36, x) == field(t, x) == field(t, x + 36)
    periods = [p for p in range(1, 37) if all(field(t + p, 0) == field(t, 0) for t in range(36))]
    assert periods == [36]
    # Finite patches of the published repair-H construction.  The desired
    # center is held fixed and the west is reconstructed, exactly as in conf.
    # This checks witnesses; it does not replace EtherFork's compactness proof.
    patches = []
    for horizon in (36, 72, 108):
        future = horizon + 12
        right_width = 2 * future + horizon + 3
        clock = [field(t, 0) for t in range(future + 1)]
        east = [[clock[0]] + [field(0, x) ^ int(x == horizon + 1) for x in range(1, right_width + 1)]]
        for t in range(future):
            old = east[-1]
            east.append([clock[t + 1]] + [rule(old[x - 1], old[x], old[x + 1]) for x in range(1, len(old) - 1)])
        columns = {0: clock, 1: [row[1] for row in east]}
        for depth in range(1, future + 1):
            center, right = columns[1 - depth], columns[2 - depth]
            columns[-depth] = [center[t + 1] ^ (center[t] | right[t]) for t in range(len(center) - 1)]
        for t in range(horizon + 1):
            tip = horizon + 1 - t
            assert all(east[t][x] == field(t, x) for x in range(tip))
            assert east[t][tip] != field(t, tip)
        mask_diffs = [t for t in range(future + 1) if (clock[t] | east[t][1]) != (field(t, 0) | field(t, 1))]
        assert mask_diffs[0] == horizon and clock[horizon] == 0
        western_arrivals = []
        for depth in range(1, horizon + 1):
            diffs = [t for t, value in enumerate(columns[-depth]) if value != field(t, -depth)]
            assert diffs[0] == horizon + 1 - depth
            western_arrivals.append(diffs[0])
        patches.append({"flip_at": horizon + 1, "first_mask_split": mask_diffs[0], "first_western_arrivals_depths_1_to_4": western_arrivals[:4], "center_prefix_matches_through": future})
    return {"local_updates_checked": 36 * 36, "least_center_period": 36, "center_word": ''.join(str(field(t, 0)) for t in range(36)), "finite_repair_patches": patches, "universal_result": "EtherFork.masked; needs the preserved Lean replay"}


def period10():
    rows = lean_list("rule30-040/recurrence/PeriodTenControl.lean", "rows")
    assert len(rows) == 10

    def field(t, x):
        return rows[t % 10] >> (x % 155) & 1

    for t in range(10):
        for x in range(155):
            assert field(t + 1, x) == rule(field(t, x - 1), field(t, x), field(t, x + 1))
        assert field(t, 0) == int(t % 2 == 0)
    windows = []
    for launch in (8, 10):
        ages = [launch + 2 * i for i in range(4)]
        east = [str(field(t, 1)) + str(field(t, 2)) for t in ages]
        west = [field(t, -2) for t in ages]
        windows.append({"launch": launch, "east": east, "west": west, "west_xor": sum(west) % 2})
    assert windows[0]["east"] == ["00", "10", "11", "01"] and windows[0]["west_xor"] == 1
    assert windows[1]["east"] == ["10", "11", "01", "11"] and windows[1]["west_xor"] == 0
    return {"local_updates_checked": 1550, "spatial_period": 155, "temporal_period": 10, "center": "10", "windows": windows}


def singleton_controls(rows):
    result = []
    for ages in ([16, 37, 58, 79], [292, 293, 294, 295]):
        observations = []
        for t in ages:
            reading = [int(0 in rows[t]), int(0 in rows[t + 1]), int(1 in rows[t]), int(2 in rows[t]), int(-2 in rows[t]), int(0 in rows[t + 2])]
            observations.append({"t": t, "c": reading[0], "c_next": reading[1], "east": ''.join(map(str, reading[2:4])), "west": reading[4], "c_two": reading[5], "six_bit_reading": ''.join(map(str, reading))})
        result.append({"observations": observations, "western_xor": sum(o["west"] for o in observations) % 2})
    assert [o["six_bit_reading"] for o in result[0]["observations"]] == ["100110", "100011", "101101", "101001"]
    assert [o["six_bit_reading"] for o in result[1]["observations"]] == ["000000", "000110", "001100", "001000"]
    return result


def strip_step(row, left, right, width):
    return sum(rule(left if j == 0 else row >> (j - 1) & 1, row >> j & 1, right if j + 1 == width else row >> (j + 1) & 1) << j for j in range(width))


def loops68():
    text = source("rule30-039/StripLiftWitness.lean")
    data = []
    for name in ("altA", "altB"):
        match = re.search(r"private def " + name + r" := state 8 alt \(by decide\) 1 (\[[^\n]+\])", text)
        rows = ast.literal_eval(match.group(1))
        match = re.search(r"valid 68 (\d+) (\d+) " + name, text)
        left, right = map(int, match.groups())
        assert len(rows) == 68
        for t, row in enumerate(rows):
            assert row >> 1 & 1 == int((t + 1) % 2 == 0)
            assert strip_step(row, left >> t & 1, right >> t & 1, 11) == rows[(t + 1) % 68]
            for width in range(3, 12):
                boundary = right >> t & 1 if width == 11 else row >> width & 1
                assert strip_step(row & ((1 << width) - 1), left >> t & 1, boundary, width) == rows[(t + 1) % 68] & ((1 << width) - 1)
        data.append({"name": name, "rows": rows, "left": left, "right": right, "mask": ''.join(str(int(bool(row & 6))) for row in rows)})
    assert data[0]["rows"][0] == data[1]["rows"][0] == 4
    mismatches = [t for t in range(68) if data[0]["mask"][t] != data[1]["mask"][t]]
    assert mismatches[0] == 12
    return {"loop_length": 68, "updates_checked": 136, "common_initial_row": 4, "eastern_projection_widths": list(range(1, 10)), "mask_mismatches": mismatches, "masks": [d["mask"] for d in data], "limitation": "Driven strips, with exterior boundary inputs; not a singleton history or arbitrary full-line loop concatenation"}


def four_site():
    modes = ("start", "one", "zero1", "zero2", "zero3", "zero4", "dead")
    text = source("rule30-036/EastLanguage.lean")
    masks = {m: int(re.search(r"\| \." + m + r" => (\d+)", text).group(1)) for m in modes}

    def mode_step(m, bit):
        if m == "dead" or (m == "one" and bit):
            return "dead"
        if bit:
            return "one"
        return {"start": "zero1", "one": "zero1", "zero1": "zero2", "zero2": "zero3", "zero3": "zero4", "zero4": "dead"}[m]

    for mode in modes:
        for observed in (0, 1):
            image = set()
            for row in range(16):
                if not masks[mode] >> row & 1:
                    continue
                for e, f in itertools.product((0, 1), repeat=2):
                    mid = strip_step(row, 1, e, 4)
                    if mid & 1 == observed:
                        image.add(strip_step(mid, 0, f, 4))
            got = sum(1 << row for row in image)
            assert got == masks[mode_step(mode, observed)]
    # Reproduce every payload of eight bits and decode it exactly.
    for payload in itertools.product((0, 1), repeat=8):
        word = [b for p in payload for b in (1, 0, p, 0)]
        mode = "start"
        for bit in word:
            mode = mode_step(mode, bit)
            assert mode != "dead"
        assert tuple(word[2::4]) == payload
    return {"complete_nondeterministic_transition_images_checked": 14, "mode_masks": masks, "mode_population": {k: v.bit_count() for k, v in masks.items()}, "language": "avoids 11 and 00000", "payloads_checked": 256, "frame": "1,0,payload,0", "universal_result": "EastLanguage.language and EastInfinite.admitted/trace/halfplane; the coherent infinite construction is a Lean theorem, not a numerical inference"}


def shadow(singleton):
    # A fully specified instance of DeepShadow.retained's construction.
    k, m, diameter, horizon, halfwidth, collar, age = 3, 3, 2, 4, 4, 2, 48
    assert k + horizon + halfwidth + 1 + m * (diameter + 2 * k + 1) + collar < age
    positions = [k + horizon + halfwidth + 1 + i * (diameter + 2 * k + 1) for i in range(m + 1)]
    target_age = age + k
    query_range = range(-target_age, target_age + 1)

    def tests(run):
        return [sum(x in run[k] for x in query_range) % 2,
                sum(x in run[k] and x + 1 in run[k] for x in query_range) % 2,
                sum(x in run[k + 1] for x in query_range) % 2]

    target = tests(singleton[age:])
    selected = None
    for mask in range(1, 1 << (m + 1)):
        flips = {x for i, x in enumerate(positions) if mask >> i & 1}
        older = singleton[age] ^ flips
        run = trajectory(older, k + 64)
        if tests(run) == target:
            selected = mask, flips, run
            break
    assert selected is not None
    mask, flips, run = selected
    q = max(flips)
    for t in range(k + 65):
        assert min(run[t]) == -(age + t) and max(run[t]) == age + t
        assert (q + t in run[t]) != (q + t in singleton[age + t])
        assert all((x in run[t]) == (x in singleton[age + t]) for x in range(q + t + 1, age + t + 1))
    for t in range(65):
        row, ref = run[k + t], singleton[target_age + t]
        if t <= horizon:
            assert all((x in row) == (x in ref) for x in range(-halfwidth, halfwidth + 1))
        assert all((x in row) == (x in ref) for x in range(-(target_age + t), -(target_age + t) + collar + 1))
        assert all((x in row) == (x in ref) for x in range(target_age + t - collar, target_age + t + 1))
    return {"parameters": {"k": k, "m": m, "D": diameter, "H": horizon, "W": halfwidth, "R": collar, "B": age}, "candidate_flip_sites": positions, "nonzero_switch_mask": mask, "flips": sorted(flips), "three_parities": target, "central_box_checked_through": horizon, "collars_and_propagating_discrepancy_checked_through": 64, "finite_ancestry_ticks": k, "universal_result": "DeepShadow.retained; bounded numerical checks do not replace its all-time collars and Outside proof"}


def rule150():
    rows = trajectory({0}, 1024, linear=True)
    assert all(0 in row for row in rows)
    for t in range(512):
        assert 1 not in rows[2 * t]
        assert (1 in rows[2 * t + 1]) != (1 in rows[t])
    punctures = []
    for k in range(9):
        d = 1 << k
        a, b = d - 1, 2 * d - 1
        assert (1 in rows[a]) != (1 in rows[b])
        for j in range(1, d):
            assert (1 in rows[a - j]) == (1 in rows[b - j])
            assert (1 in rows[a + j]) == (1 in rows[b + j])
        punctures.append({"k": k, "ages": [a, b], "neighbor": [int(1 in rows[a]), int(1 in rows[b])]})
    squares = []
    for a, b in itertools.product((0, 1), repeat=2):
        seed = ({-1, 1} if a else set()) | ({-2, 2} if b else set())
        run = trajectory(seed, 2, linear=True)
        assert all(0 not in r for r in run)
        squares.append({"east": str(a) + str(b), "west": b, "center": [0, 0, 0]})
    return {"singleton_center_black_through": 1024, "neighbor_recursion_instances": 512, "punctured_controls": punctures, "four_reflected_finite_seed_square": squares}


def preserved_scripts():
    result = {}
    for name in ("strip_controls", "grammar_controls"):
        path = STUDIES / "rule30-039" / (name + ".py")
        data = subprocess.check_output([sys.executable, "-B", str(path)])
        expected = path.with_suffix(".json").read_bytes()
        assert data == expected
        result[name] = {"archived_output_byte_identical": True, "output_sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}
    path = STUDIES / "rule30-040/recurrence/periodic_control_search.py"
    data = subprocess.check_output([sys.executable, "-B", str(path)])
    assert data == b"fixed time period 10 shortest certified-cycle candidate (155, 581, 630, [2, 3, 1, 3, 0])\n"
    result["periodic_control_search"] = {"output": data.decode().strip(), "output_sha256": hashlib.sha256(data).hexdigest()}
    return result


def fresh_lean(kit, baseline_cache, work):
    """Replay unchanged source modules; use the original 034 replay as well.

    The small dependency closure is copied byte for byte, including imports.
    No proof, theorem statement, or import is removed or replaced.
    """
    kit, baseline_cache = Path(kit).resolve(), Path(baseline_cache).resolve()
    work = Path(work).resolve() if work else Path(tempfile.mkdtemp(prefix="rule30-041-controls-lean-"))
    work.mkdir(parents=True, exist_ok=True)
    assert not any(work.iterdir()), "Lean replay directory must be empty"
    env = dict(os.environ)
    elan = Path.home() / ".elan/bin"
    env["PATH"] = str(elan) + os.pathsep + env.get("PATH", "")
    lake = shutil.which("lake", path=env["PATH"])
    assert lake, "Lake is unavailable"
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=kit).decode().strip()
    assert revision in ("6289b3b984d26df4885564eced98164cad388bd2", "5fb591588cfa869bfdc47946799b5ddd70a903d1")
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--", "Check.lean", "lean", "equivalents", "lean-toolchain"], cwd=kit, check=True)
    assert (baseline_cache / "prepared-kit").read_text().strip() == revision
    directories = [STUDIES / d for d in ("rule30-036", "rule30-039", "rule30-040", "rule30-040/overlap", "rule30-040/recurrence")]
    roots = ("Infinite", "StripLiftWitness", "JointTimingControls", "PeriodTenControl")
    sources, order, externals = {}, [], set()

    def visit(module):
        if module in sources:
            return
        paths = [d / (module + ".lean") for d in directories if (d / (module + ".lean")).exists()]
        assert len(paths) == 1, (module, paths)
        path = paths[0]
        data = path.read_bytes()
        committed = subprocess.check_output(["git", "show", BASELINE + ":" + str(path.relative_to(ROOT))], cwd=ROOT)
        assert data == committed
        sources[module] = path
        for dep in re.findall(r"^import ([\w.]+)", data.decode(), re.M):
            if any((d / (dep + ".lean")).exists() for d in directories):
                visit(dep)
            else:
                assert dep.startswith(("Mathlib.", "Ruliology.", "Lean", "Init", "Std")), dep
                externals.add(dep)
        order.append(module)

    for module in roots:
        visit(module)
    for module in order:
        shutil.copyfile(sources[module], work / (module + ".lean"))
    source_hashes = {module: hashlib.sha256(sources[module].read_bytes()).hexdigest() for module in order}

    def logged(command, name, cwd=work):
        print("Fresh Lean control replay: " + name, file=sys.stderr, flush=True)
        log = work / (name + ".log")
        with log.open("w") as stream:
            subprocess.run(command, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT, check=True)
        return log

    targets = ["+" + dep for dep in sorted(externals) if dep.startswith(("Mathlib.", "Ruliology."))]
    logged([lake, "build", *targets], "dependencies", kit)
    lean_path = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=kit, env=env).decode().strip()
    prefix = subprocess.check_output([lake, "env", "lean", "--print-prefix"], cwd=kit, env=env).decode().strip()
    lean, checker = str(Path(prefix) / "bin/lean"), str(Path(prefix) / "bin/leanchecker")
    env["LEAN_PATH"] = str(work) + os.pathsep + lean_path
    env["PATH"] = str(Path(prefix) / "bin") + os.pathsep + env["PATH"]
    for module in order:
        logged([lean, "-o", module + ".olean", module + ".lean"], "compile-" + module)
    results = {}
    for module in roots:
        text = sources[module].read_text()
        namespace = re.search(r"^namespace (Rule30Submission\.[\w.]+)", text, re.M).group(1)
        heads = [namespace + "." + name for name in re.findall(r"^theorem ([\w]+)", text, re.M)]
        # Legacy modules need not import the official prize statements on
        # their own.  The qualified copy adds exactly one statement import
        # before the entire original file, including its original imports.
        # This makes the original declarations local to the checked module.
        # No original file, theorem statement, or proof text is edited.
        entry = "Qualified" + module
        (work / (entry + ".lean")).write_bytes(b"import Ruliology.CellularAutomata.Rule30Prize\n" + sources[module].read_bytes())
        logged([lean, "-o", entry + ".olean", entry + ".lean"], "compile-" + entry)
        command = [lean, "--run", str(kit / "Check.lean"), entry, "--claim", "partial"]
        for head in heads:
            command.extend(("--headline", head))
        check_log = logged(command, "check-" + module)
        records = [json.loads(line) for line in check_log.read_text().splitlines() if line.startswith("{")]
        assert len(records) == 1
        check = records[0]
        assert check["verdict"] == "pass" and check["replay"]["ok"] and not check["newAxioms"]
        logged([checker, module], "kernel-" + module)
        logged([checker, entry], "kernel-" + entry)
        audit = work / ("Audit" + module + ".lean")
        audit.write_text((kit / "Check.lean").read_text() + "\n" + f'''
open Lean in
#eval do
  let (env, decls) ← Rule30Check.replayModule `{entry}
  let mut used : Array Name := #[]
  for (name, ci) in decls.toArray do
    if ci matches .axiomInfo _ then throw (IO.userError s!"Local axiom: {{name}}")
    for ax in Rule30Check.axiomsOf env name do
      unless Rule30Check.standardAxioms.contains ax do
        throw (IO.userError s!"Nonstandard axiom {{ax}} in {{name}}")
      unless used.contains ax do used := used.push ax
  IO.println s!"All {{decls.size}} local declarations passed transitive axiom audit. Union: {{used.qsort Name.lt}}"
''')
        audit_log = logged([lean, audit.name], "audit-" + module)
        results[module] = {"qualification_entry": entry, "packaging_transformation": "Prepend exactly 'import Ruliology.CellularAutomata.Rule30Prize\\n' to the original source bytes, retaining every original import, definition, theorem statement, and proof.", "original_source_sha256": source_hashes[module], "entry_source_sha256": hashlib.sha256((work / (entry + ".lean")).read_bytes()).hexdigest(), "headlines": check["headlines"], "replay": check["replay"], "verdict": check["verdict"], "standalone_kernel_replay": "unchanged module and qualified copy both passed", "axiom_audit": audit_log.read_text().strip()}
    # The original, source-hash-gated replay covers permanent cancellation,
    # finite-shadow ancestry, and the actual Rule 150 singleton theorem.
    old_log = logged(["bash", str(STUDIES / "rule30-034/replay.sh"), str(kit), str(baseline_cache)], "original-rule30-034", ROOT)
    old = old_log.read_text()
    assert "Standalone kernel replay passed." in old and "local declarations passed transitive axiom audit" in old
    records = [json.loads(line) for line in old.splitlines() if line.startswith('{"claim":')]
    assert len(records) == 1 and records[0]["verdict"] == "pass" and records[0]["replay"]["ok"]
    needed = {"Rule30Submission.EtherFork.masked", "Rule30Submission.DeepShadow.retained", "Rule30Submission.Front150.punctured"}
    selected = [h for h in records[0]["headlines"] if h["name"] in needed]
    assert len(selected) == len(needed) and all(h["ok"] for h in selected)
    results["original-rule30-034"] = {"headlines": selected, "replay": records[0]["replay"], "verdict": "pass", "standalone_kernel_replay": "passed", "axiom_audit": [line for line in old.splitlines() if "local declarations passed transitive axiom audit" in line][-1]}
    return {"official_kit": revision, "work_directory": str(work), "source_copy_sha256": source_hashes, "module_order": order, "results": results, "log_sha256": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(work.glob("*.log"))}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-kit", help="Pinned official kit with configured Mathlib dependencies")
    parser.add_argument("--baseline-cache", help="Preserved prepared cache containing R033; required with --lean-kit")
    parser.add_argument("--lean-work", help="Empty directory for fresh unchanged-source Lean replay files and logs")
    args = parser.parse_args()
    assert bool(args.lean_kit) == bool(args.baseline_cache), "Supply --lean-kit and --baseline-cache together"
    singleton = trajectory({0}, 300)
    report = {
        "baseline": BASELINE,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "classification": "Fresh exact Python control computations plus separately labelled archived Lean evidence; no claim of fresh universal kernel replay",
        "source_provenance": source_audit(),
        "period36": period36(),
        "period10_separated_windows": period10(),
        "singleton_and_compensation": singleton_controls(singleton),
        "alternating_68_tick_loops": loops68(),
        "four_site_information": four_site(),
        "finite_shadow_instance": shadow(singleton),
        "rule150": rule150(),
        "unchanged_existing_scripts": preserved_scripts(),
        "archived_qualification": archived_audit(),
    }
    if args.lean_kit:
        report["fresh_lean_qualification"] = fresh_lean(args.lean_kit, args.baseline_cache, args.lean_work)
        report["classification"] = "Fresh exact Python computations and fresh unchanged-source Lean control replays; archived evidence remains separately labelled"
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
