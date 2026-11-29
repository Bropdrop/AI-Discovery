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
  for path in "$cache"/{R017,R018,R019,PeriodEcho,Diamond,Pivot,R026,R027,R028,R029,R030,R031,R031Fork,R032}.{lean,olean}; do
    cp "$path" "$work/"
  done
else
  bash "$study/../rule30-033/prepare.sh" "$kit" "$work"
fi
cd "$work"
echo '72e264e882c1eeeb291b1a29b7e427b7285d0bffb0748d08db68d4ac87d012a5  R026.lean' | sha256sum -c -
echo 'a78995328a152079e4b5a28c05ca6b2b87a6a03fab9fd167003e9f9628f3685e  R027.lean' | sha256sum -c -
echo 'ba6362b751b58923f160551837429ccfbca221a2862762ea9423919c26f21968  R028.lean' | sha256sum -c -
echo '7f6457dae09d19371db4153977ce2b7cf4552f035734a613b97bc8de746c25c1  R029.lean' | sha256sum -c -
echo 'c5ca65310fb7773d072f592c4f0b82f3165b27baf0de083bb26e3c86ef9fb9ac  R030.lean' | sha256sum -c -
echo '44fa03e5a7f1ca3fc5373854ef52a484daf918a250e1152d24cc8e4435df6931  R031.lean' | sha256sum -c -
echo 'edcfb6bc962c5f6a10d48b1afe4e88b7d7f1f70104bf7815ee4092176f922ff7  R031Fork.lean' | sha256sum -c -
echo 'a766cd427b82317e8228352c01ca7ac008374c9bbc24251b163b93989f766f17  R032.lean' | sha256sum -c -
# Byte-identical to the RULE30-033 submission source checked on both pins.
# Compile it as R033 so the local declaration audit measures only RULE30-034.
parts=(MeasureBound MultiReset BondControl Coupled RayEther LinearFree BondConstraint PhaseTriangle ConeLimit FiniteHorizon Admitted ClockBranches Incoming MovingEdge SingletonDensity SeedInvariant Collars)
imports=(Mathlib.Analysis.SpecificLimits.Basic Mathlib.Data.Fintype.Pigeonhole Mathlib.Topology.Compactness.Compact Mathlib.Topology.Instances.Discrete Mathlib.Topology.Sequences Ruliology.CellularAutomata.Rule30FiniteConfigs)
{
  printf 'import R032\n'
  printf 'import %s\n' "${imports[@]}"
  for part in "${parts[@]}"; do
    printf '\n'
    sed '/^import /d' "$study/../rule30-033/$part.lean"
    printf '\n'
  done
} > R033.lean
echo '090ba33f001a932a373153c817d0b597f39548681fad0197117256715e0ef0a8  R033.lean' | sha256sum -c -
cd "$kit"
targets=()
for dep in "${imports[@]}"; do targets+=("+$dep"); done
lake build "${targets[@]}"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
bin="$(lake env lean --print-prefix)/bin"
cd "$work"
"$bin/lean" -o R033.olean R033.lean
sha256sum {R017,R018,R019,PeriodEcho,Diamond,Pivot,R026,R027,R028,R029,R030,R031,R031Fork,R032,R033}.{lean,olean} > prepared.sha256
printf '%s\n' "$revision" > prepared-kit
"$bin/lean" --version
echo "Baseline prepared at $work"
