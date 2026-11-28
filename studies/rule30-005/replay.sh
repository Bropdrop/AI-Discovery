#!/usr/bin/env bash
# Clean builds need only the kit's pinned core-Lean subproject.
set -euo pipefail
study=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "${1:?supply a pinned Rule30PrizeKit checkout}" && pwd)
pin=5fb591588cfa869bfdc47946799b5ddd70a903d1
test "$(git -C "$kit" rev-parse HEAD)" = "$pin"
git -C "$kit" diff --quiet HEAD -- Check.lean lean lean-toolchain lake-manifest.json
test "$(cat "$kit/lean-toolchain")" = leanprover/lean4:v4.35.0
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$kit/lean"
lake build +Ruliology.CellularAutomata.Rule30Prize +Ruliology.CellularAutomata.Rule30FiniteWhiteRuns +Ruliology.CellularAutomata.Rule30CenterRuns +Ruliology.CellularAutomata.Rule30FiniteDiagonals +Ruliology.CellularAutomata.Rule30ControlledResponse
compiler="$(lake env lean --print-prefix)/bin/lean"
"$compiler" --version | tee "$work/version"
grep -q 'version 4.35.0,.*eb6cafb7290e8bd5f2937522d8d804f58f02bafc' "$work/version"
export LEAN_PATH="$work:$kit/lean/.lake/build/lib/lean"
cd "$work"
cp "$study/Rule30Submission.lean" .
sha256sum Rule30Submission.lean
"$compiler" -o Rule30Submission.olean Rule30Submission.lean
args=()
while IFS= read -r name; do args+=(--headline "Rule30Submission.$name"); done < "$study/headlines.txt"
"$compiler" --run "$kit/Check.lean" Rule30Submission --claim partial "${args[@]}"
"$(dirname "$compiler")/leanchecker" Rule30Submission
echo 'Standalone leanchecker passed.'
cat "$kit/Check.lean" > Audit.lean
cat >> Audit.lean <<'LEAN'

open Lean in
#eval do
  let (env, decls) ← Rule30Check.replayModule `Rule30Submission
  let mut used : Array Name := #[]
  for (name, ci) in decls.toArray do
    if ci matches .axiomInfo _ then throw (IO.userError s!"Local axiom: {name}")
    for ax in Rule30Check.axiomsOf env name do
      unless Rule30Check.standardAxioms.contains ax do
        throw (IO.userError s!"Nonstandard axiom {ax} in {name}")
      unless used.contains ax do used := used.push ax
  IO.println s!"All {decls.size} local declarations passed transitive axiom audit. Union: {used.qsort Name.lt}"
LEAN
"$compiler" Audit.lean
python3 "$study/check_examples.py" | diff - "$study/evidence/examples.json"
python3 "$study/rank_certificate.py" | diff - "$study/evidence/rank.json"
echo 'Budget-five graph, rank table and radius-13 obstruction independently reproduced.'
echo 'Independent finite light-cone implementation agreed with all example receipts.'
