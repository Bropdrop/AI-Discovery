#!/usr/bin/env bash
# Supply a disposable checkout of the verifier's kit, with the official dependencies installed.
set -euo pipefail
research_dir=$(cd "$(dirname "$0")" && pwd)
kit_dir=$(cd "${1:?supply a disposable Rule30PrizeKit checkout}" && pwd)
cd "$kit_dir"
test "$(git rev-parse HEAD)" = 5fb591588cfa869bfdc47946799b5ddd70a903d1
test "$(cat lean-toolchain)" = leanprover/lean4:v4.35.0
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
if ! cmp -s "$research_dir/Rule30Submission.lean" Rule30Submission.lean; then
    git diff --quiet HEAD -- Rule30Submission.lean || { echo 'Checkout contains another proof.' >&2; exit 1; }
    cp "$research_dir/Rule30Submission.lean" Rule30Submission.lean
fi
lake build Rule30Submission
headlines=(official_witness_form black_diagonal_window arbitrary_window_saving interior_mismatch
    repunit_strict mismatch_between_repunits center_black_between_repunits cofinal_off_repunit
    problem1_of_rational_inverse problem1_of_polynomial_driver every_prefix_has_driver
    interval_flux left_parity_eq_masked_right left_parity_between_repunits no_relation_iff_separates
    problem1_iff_forward_separation no_inverse_iff_inverse_separation no_power_quotient_inverse
    transcendental_completion algebraic_of_either_relation every_prefix_allows_neither_relation
    DriverCompletion.every_higher_degree_completion)
args=()
for name in "${headlines[@]}"; do args+=(--headline "Rule30Submission.$name"); done
lake env lean --run Check.lean Rule30Submission --claim partial "${args[@]}"
lake env leanchecker Rule30Submission
echo 'Independent leanchecker executable passed.'
# Reuse the verifier's own environment replay and dependency traversal on internal constants too.
audit_file=$(mktemp --suffix=.lean)
trap 'rm -f "$audit_file"' EXIT
cat Check.lean > "$audit_file"
cat >> "$audit_file" <<'LEAN'

open Lean in
#eval do
  let (env, mine) ← Rule30Check.replayModule `Rule30Submission
  let mut used : Array Name := #[]
  for (name, _) in mine.toArray do
    let axioms := Rule30Check.axiomsOf env name
    for ax in axioms do
      unless Rule30Check.standardAxioms.contains ax do
        throw (IO.userError s!"Nonstandard dependency {ax} of {name}")
      unless used.contains ax do used := used.push ax
  IO.println s!"All {mine.size} local declarations passed transitive axiom audit. Union: {used.qsort Name.lt}"
LEAN
lake env lean "$audit_file"
python3 "$research_dir/experiment.py" | diff - "$research_dir/evidence/experiment.json"
echo 'Experiment reproduced.'
