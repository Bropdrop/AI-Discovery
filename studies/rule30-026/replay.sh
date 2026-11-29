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
lake build +Rule30PrizeKit +Ruliology.CellularAutomata.Rule30LeftUnbounded +Ruliology.CellularAutomata.Rule30RightPeriods +Ruliology.CellularAutomata.Rule30Window +Mathlib.GroupTheory.OrderOfElement +Mathlib.RingTheory.Polynomial.Chebyshev +Mathlib.Algebra.CharP.Two +Mathlib.Algebra.Polynomial.Degree.Operations
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
bin="$(lake env lean --print-prefix)/bin"
export PATH="$bin:$PATH"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
export LEAN_PATH="$work:$LEAN_PATH"
parent="$study/../rule30-017/SourceMemory.lean"
test "$(sha256sum "$parent" | cut -d' ' -f1)" = ffa13aea531a16a978ad96018dc4951abc6bb852a36f9ee3cfd8b34b09371e3b
cp "$parent" R017.lean
"$bin/lean" -o R017.olean R017.lean
previous="$study/../rule30-018/Blocks.lean"
test "$(sha256sum "$previous" | cut -d' ' -f1)" = 7bc1a5e27ba74c75f34aa42a3734e466a614724bc7a1a8b936a6e9ae87cfeeb8
cp "$previous" R018.lean
"$bin/lean" -o R018.olean R018.lean
previous="$study/../rule30-019/Filter.lean"
test "$(sha256sum "$previous" | cut -d' ' -f1)" = e4281a559b8a0576d413e33b73223691c88859b59adc87ab40547c486a54d92b
cp "$previous" R019.lean
"$bin/lean" -o R019.olean R019.lean
prior="$study/../rule30-025"
for item in "PeriodEcho daa98e83b0fdc1eaeaff819c6b3f7ec750f8f655b85a9332335b4d9bb3a95dd5" \
            "Diamond 634f436aba29250895c6c920e07cb87d0eddf4e6641e2b9e0f454d100abe05e1" \
            "Pivot f2ca0340f1ca72048f1c9f6ca90ede94b33bd205175321717a1d17e4a9cad402"; do
  read -r module digest <<< "$item"
  test "$(sha256sum "$prior/$module.lean" | cut -d' ' -f1)" = "$digest"
  cp "$prior/$module.lean" "$module.lean"
  "$bin/lean" -o "$module.olean" "$module.lean"
done
parts=(Polynomial Scale Controls Pairing MovingPoly EastFold Eval High WestPhase FoldPeriod WestShort ShortFold Fringe FringeFold Live21 RayAction Region Flux Joined PhysicalBand Stride Interior Qualified)
cat > Rule30Submission.lean <<'LEAN'
import Diamond
import Pivot
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic
LEAN
args=()
for part in "${parts[@]}"; do
  sha256sum "$study/$part.lean" | awk -v file="$part.lean" '{print $1, file}'
  sed '/^import /d' "$study/$part.lean" >> Rule30Submission.lean
  ns=$(awk '/^namespace Rule30Submission[.]/ {print $2; exit}' "$study/$part.lean")
  while read -r name; do args+=(--headline "$ns.$name"); done < <(awk '/^theorem /{print $2}' "$study/$part.lean")
done
"$bin/lean" --version
sha256sum Rule30Submission.lean
"$bin/lean" -o Rule30Submission.olean Rule30Submission.lean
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

python3 "$prior/controls.py" | diff - "$prior/evidence/controls.log"
echo "Direct nonlinear controls reproduced."
