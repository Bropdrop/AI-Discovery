#!/usr/bin/env bash
# Assemble the official one-module format in a fresh temporary directory.
set -euo pipefail
research_dir=$(cd "$(dirname "$0")" && pwd)
baseline_dir="$research_dir/../rule30-001"
kit_dir=$(cd "${1:?supply a checkout of the pinned Rule30PrizeKit}" && pwd)
cd "$kit_dir"
test "$(git rev-parse HEAD)" = 5fb591588cfa869bfdc47946799b5ddd70a903d1
test "$(cat lean-toolchain)" = leanprover/lean4:v4.35.0
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
git diff --quiet HEAD -- Check.lean lean equivalents Rule30PrizeKit.lean lean-toolchain lake-manifest.json
(cd "$baseline_dir" && sha256sum -c --quiet SHA256SUMS)
(cd "$research_dir/../rule30-002" && sha256sum -c --quiet SHA256SUMS)
(cd "$research_dir/../rule30-003" && sha256sum -c --quiet SHA256SUMS)
scratch_dir=$(mktemp -d)
trap 'rm -rf "$scratch_dir"' EXIT
syncsrc="$research_dir/../rule30-003/Discrepancy.lean"
src="$research_dir/Ancestors.lean"
test "$(head -n1 "$src")" = 'import Rule30Submission'
awk '/^import / && $2 != "Rule30Submission"' "$src" "$syncsrc" > "$scratch_dir/Rule30Submission.lean"
cat "$baseline_dir/Rule30Submission.lean" >> "$scratch_dir/Rule30Submission.lean"
tail -n +2 "$research_dir/../rule30-002/Structural.lean" >> "$scratch_dir/Rule30Submission.lean"
awk '!/^import /' "$syncsrc" "$src" >> "$scratch_dir/Rule30Submission.lean"
mapfile -t dependencies < <(awk '/^import / {print "+" $2}' "$scratch_dir/Rule30Submission.lean")
lake build "${dependencies[@]}"
export LEAN_PATH="$scratch_dir:$(lake env printenv LEAN_PATH)"
compiler=$(lake env lean --print-prefix)/bin/lean
checker="$(dirname "$compiler")/leanchecker"
export PATH="$(dirname "$compiler"):$PATH"
cd "$scratch_dir"
"$compiler" --version
sha256sum Rule30Submission.lean
"$compiler" -o Rule30Submission.olean Rule30Submission.lean
baseline_headlines=(official_witness_form black_diagonal_window arbitrary_window_saving interior_mismatch
    repunit_strict mismatch_between_repunits center_black_between_repunits cofinal_off_repunit
    problem1_of_rational_inverse problem1_of_polynomial_driver every_prefix_has_driver
    interval_flux left_parity_eq_masked_right left_parity_between_repunits no_relation_iff_separates
    problem1_iff_forward_separation no_inverse_iff_inverse_separation no_power_quotient_inverse
    transcendental_completion algebraic_of_either_relation every_prefix_allows_neither_relation
    DriverCompletion.every_higher_degree_completion)
headlines=(corrected_step weighted_interval_balance dyadic_wave dyadic_weight_kernel boundary_only_iff
    time_balance dyadic_time_balance seed_boundary_only_iff joint_suffix_certificate joint_degree_certificate
    periodic_parity_certificate shared_aperiodic_phase defect_eq_update_error prefix_iff_no_defect
    true_driven_parity problem1_iff_periodic_candidate_defect prescribed_first_defect
    temporal_cut_balance second_bond_blocks second_bond_repunit)
args=()
for name in "${baseline_headlines[@]}"; do args+=(--headline "Rule30Submission.$name"); done
for name in "${headlines[@]}"; do args+=(--headline "Rule30Submission.Structural.$name"); done
while read -r name; do args+=(--headline "Rule30Submission.Sync.$name"); done < "$research_dir/../rule30-003/headlines.txt"
while read -r name; do args+=(--headline "Rule30Submission.Ancestors.$name"); done < "$research_dir/headlines.txt"
"$compiler" --run "$kit_dir/Check.lean" Rule30Submission --claim partial "${args[@]}"
"$checker" Rule30Submission
echo 'Separate leanchecker executable passed.'
audit_file="$scratch_dir/Audit.lean"
cat "$kit_dir/Check.lean" > "$audit_file"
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
"$compiler" "$audit_file"
python3 "$research_dir/../rule30-003/witnesses.py" | diff - "$research_dir/../rule30-003/evidence/witnesses.json"
python3 "$research_dir/witnesses.py" | diff - "$research_dir/evidence/witnesses.json"
echo 'Finite adversarial experiment reproduced.'
