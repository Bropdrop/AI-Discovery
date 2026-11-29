#!/usr/bin/env bash
set -euo pipefail
study=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "${1:?supply one of the pinned official kit checkouts}" && pwd)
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
if [[ -n ${3:-} ]]; then
  cache=$(cd "$3" && pwd)
  [[ $(cat "$cache/prepared-kit") == "$revision" ]]
  (cd "$cache" && sha256sum -c prepared.sha256)
  for path in "$cache"/{R017,R018,R019,PeriodEcho,Diamond,Pivot,R026}.{lean,olean}; do
    cp "$path" "$work/"
  done
else
  bash "$study/../rule30-027/prepare.sh" "$kit" "$work"
fi
cd "$work"
echo '72e264e882c1eeeb291b1a29b7e427b7285d0bffb0748d08db68d4ac87d012a5  R026.lean' | sha256sum -c -
# Retain the exact archive order and original import header, independently of
# whatever additional modules the next research stage may introduce.
parts=(Alignment BondErase BondPulse Collision ControlCore ControlSeam JointSeam NestBond NestCoeff NestEcho BondFringe CounterCone Progression NestTransfer NestSlice NestRescale NestWhole NestControls)
imports=(Mathlib.Algebra.Polynomial.Coeff Mathlib.Algebra.Polynomial.Expand Mathlib.Data.Nat.Factorization.Basic Mathlib.Data.ZMod.Basic Mathlib.FieldTheory.Finite.Basic Mathlib.Tactic Ruliology.CellularAutomata.Rule30Diagonals Ruliology.CellularAutomata.Rule30Realization Ruliology.CellularAutomata.Rule30Window)
python3 - "$study/../rule30-027" "${parts[@]}" <<'PY'
from pathlib import Path
import sys
import re

study = Path(sys.argv[1])
names = sys.argv[2:]
archived = {p.stem for p in (study.parent / "rule30-026").glob("*.lean")}
archived.update(("Diamond", "Pivot", "PeriodEcho", "R017", "R018", "R019", "R026"))
external, bodies = set(), []
for name in names:
    text = (study / (name + ".lean")).read_text()
    body = []
    for line in text.splitlines(keepends=True):
        match = re.fullmatch(r"import\s+([\w.]+)\s*(?:--[^\n]*)?\n?", line)
        if match:
            dep = match.group(1)
            if dep not in archived and dep not in names:
                external.add(dep)
        else:
            body.append(line)
    bodies.append("\n" + "".join(body) + "\n")
header = "".join(f"import {dep}\n" for dep in ["R026", *sorted(external)])
Path("R027.lean").write_text(header + "".join(bodies))
PY
echo 'a78995328a152079e4b5a28c05ca6b2b87a6a03fab9fd167003e9f9628f3685e  R027.lean' | sha256sum -c -
cd "$kit"
targets=()
for dep in "${imports[@]}"; do targets+=("+$dep"); done
lake build "${targets[@]}"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
bin="$(lake env lean --print-prefix)/bin"
cd "$work"
"$bin/lean" -o R027.olean R027.lean
sha256sum {R017,R018,R019,PeriodEcho,Diamond,Pivot,R026,R027}.{lean,olean} > prepared.sha256
printf '%s\n' "$revision" > prepared-kit
"$bin/lean" --version
echo "Baseline prepared at $work"
