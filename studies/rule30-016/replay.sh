#!/usr/bin/env bash
set -euo pipefail
study=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "${1:?supply pinned kit}" && pwd)
revision=$(git -C "$kit" rev-parse HEAD)
case "$revision" in
  5fb591588cfa869bfdc47946799b5ddd70a903d1|6289b3b984d26df4885564eced98164cad388bd2) ;;
  *) echo "Supply a verified kit revision" >&2; exit 1 ;;
esac
echo "Official kit $revision"
git -C "$kit" diff --quiet HEAD -- Check.lean lean equivalents lean-toolchain
cd "$kit"
lake build +Rule30PrizeKit +Ruliology.CellularAutomata.Rule30Diagonals +Ruliology.CellularAutomata.Rule30Window +Ruliology.CellularAutomata.Rule30RightPeriods
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
bin="$(lake env lean --print-prefix)/bin"
export PATH="$bin:$PATH"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
parent="$study/../rule30-012/Eliminate.lean"
test "$(sha256sum "$parent" | cut -d' ' -f1)" = "4ed30dcb7545a71883e91da63b07951380d23a07859b7b8ae6516cff32845463"
cp "$parent" R012.lean
"$bin/lean" -o R012.olean R012.lean
previous="$study/../rule30-013/Separation.lean"
test "$(sha256sum "$previous" | cut -d' ' -f1)" = "45df502052c2de8fb3f3bee99482bd26e4b39b54357e0aabde49d18fbfbdcaef"
cp "$previous" R013.lean
"$bin/lean" -o R013.olean R013.lean
previous="$study/../rule30-014/Contact.lean"
test "$(sha256sum "$previous" | cut -d' ' -f1)" = "fce8ddc6e31a5acf57a3854aec39a74d0d780cf65a3ca3b0f38b88e1830f2ca1"
cp "$previous" R014.lean
"$bin/lean" -o R014.olean R014.lean
previous="$study/../rule30-015/Cuts.lean"
test "$(sha256sum "$previous" | cut -d' ' -f1)" = "5349a8277bbe9c4e9abad3560be1a5634b5ffb2c628a243102b68590bb42f1d9"
cp "$previous" R015.lean
"$bin/lean" -o R015.olean R015.lean
cp "$study/Rigidity.lean" Rule30Submission.lean
"$bin/lean" --version
sha256sum Rule30Submission.lean
"$bin/lean" -o Rule30Submission.olean Rule30Submission.lean
mapfile -t names < <(awk '/^theorem /{print $2}' Rule30Submission.lean)
args=()
for name in "${names[@]}"; do args+=(--headline "Rule30Submission.Rigidity.$name"); done
"$bin/lean" --run "$kit/Check.lean" Rule30Submission --claim partial "${args[@]}"
"$bin/leanchecker" Rule30Submission
echo 'Standalone kernel replay passed.'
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
"$bin/lean" Audit.lean
