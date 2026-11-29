#!/usr/bin/env bash
set -euo pipefail
study=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "${1:?supply the official kit checkout}" && pwd)
mkdir -p "${2:?supply an empty build directory}"
work=$(cd "$2" && pwd)
[[ -z $(ls -A "$work") ]] || { echo 'Preparation requires an empty directory.' >&2; exit 1; }
revision=$(git -C "$kit" rev-parse HEAD)
case "$revision" in
  5fb591588cfa869bfdc47946799b5ddd70a903d1|6289b3b984d26df4885564eced98164cad388bd2) ;;
  *) echo 'Unknown official kit revision.' >&2; exit 1 ;;
esac
git -C "$kit" diff --quiet HEAD -- Check.lean lean equivalents lean-toolchain
echo "Preparing official kit $revision"
cd "$kit"
lake build +Rule30PrizeKit +Ruliology.CellularAutomata.Rule30LeftUnbounded +Ruliology.CellularAutomata.Rule30RightPeriods +Ruliology.CellularAutomata.Rule30Window +Mathlib.GroupTheory.OrderOfElement +Mathlib.RingTheory.Polynomial.Chebyshev +Mathlib.Algebra.CharP.Two +Mathlib.Algebra.Polynomial.Degree.Operations
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
bin="$(lake env lean --print-prefix)/bin"
cd "$work"
build_module() {
  local source=$1 module=$2 digest=$3
  cp "$source" "$module.lean"
  echo "$digest  $module.lean" | sha256sum -c -
  "$bin/lean" -o "$module.olean" "$module.lean"
}
build_module "$study/../rule30-017/SourceMemory.lean" R017 ffa13aea531a16a978ad96018dc4951abc6bb852a36f9ee3cfd8b34b09371e3b
build_module "$study/../rule30-018/Blocks.lean" R018 7bc1a5e27ba74c75f34aa42a3734e466a614724bc7a1a8b936a6e9ae87cfeeb8
build_module "$study/../rule30-019/Filter.lean" R019 e4281a559b8a0576d413e33b73223691c88859b59adc87ab40547c486a54d92b
build_module "$study/../rule30-025/PeriodEcho.lean" PeriodEcho daa98e83b0fdc1eaeaff819c6b3f7ec750f8f655b85a9332335b4d9bb3a95dd5
build_module "$study/../rule30-025/Diamond.lean" Diamond 634f436aba29250895c6c920e07cb87d0eddf4e6641e2b9e0f454d100abe05e1
build_module "$study/../rule30-025/Pivot.lean" Pivot f2ca0340f1ca72048f1c9f6ca90ede94b33bd205175321717a1d17e4a9cad402
parts=(Polynomial Scale Controls Pairing MovingPoly EastFold Eval High WestPhase FoldPeriod WestShort ShortFold Fringe FringeFold Live21 RayAction Region Flux Joined PhysicalBand Stride Interior Qualified)
cat > R026.lean <<'LEAN'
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
for part in "${parts[@]}"; do sed '/^import /d' "$study/../rule30-026/$part.lean" >>R026.lean; done
echo '72e264e882c1eeeb291b1a29b7e427b7285d0bffb0748d08db68d4ac87d012a5  R026.lean' | sha256sum -c -
"$bin/lean" -o R026.olean R026.lean
sha256sum R017.{lean,olean} R018.{lean,olean} R019.{lean,olean} PeriodEcho.{lean,olean} Diamond.{lean,olean} Pivot.{lean,olean} R026.{lean,olean} > prepared.sha256
printf '%s\n' "$revision" > prepared-kit
"$bin/lean" --version
echo "Baseline prepared at $work"
