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
  for path in "$cache"/{R017,R018,R019,PeriodEcho,Diamond,Pivot,R026,R027,R028,R029,R030,R031,R031Fork,R032,R033,R034,R035,R036}.{lean,olean}; do
    cp "$path" "$work/"
  done
else
  bash "$study/../rule30-037/prepare.sh" "$kit" "$work"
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
echo '090ba33f001a932a373153c817d0b597f39548681fad0197117256715e0ef0a8  R033.lean' | sha256sum -c -
echo 'e4e75b7ce5433e468d42800b65fe9221d597ad1fe3e1bd2c3aadfe83338ac9b2  R034.lean' | sha256sum -c -
echo '1e24b5c11ff15b7a7c1b02a34441460a8ef207cdfc97749245d2e1d1aa13bec3  R035.lean' | sha256sum -c -
echo 'd24188ddbc20fee9e7fab795cefb021815b938598a6ded9e2e88971199438ea0  R036.lean' | sha256sum -c -
# Return uses this separately published RULE30-035 threshold theorem.
cp "$study/../rule30-035-threshold/UniformFive.lean" UniformFive.lean
echo '01ec039d2422978d89b296778ffb95495158fa2a4988b21b9e0b407e4032ef2b  UniformFive.lean' | sha256sum -c -
# Byte-identical to the RULE30-037 submission source checked on both pins.
# Compile it as R037 so the local declaration audit measures only RULE30-038.
parts=(Arrival Block Cut Joint Poly Limits EtherOrbit Tail)
imports=(Mathlib.Data.Fintype.Pigeonhole Ruliology.CellularAutomata.Rule30CenterRuns Ruliology.CellularAutomata.Rule30Ether Ruliology.CellularAutomata.Rule30WhitePulse)
{
  printf 'import R036\n'
  printf 'import %s\n' "${imports[@]}"
  for part in "${parts[@]}"; do
    printf '\n'
    sed '/^import /d' "$study/../rule30-037/$part.lean"
    printf '\n'
  done
} > R037.lean
echo '84d99870610330014fc18575e31a8ead6f6936e6940a486e322dc9f7565d2af5  R037.lean' | sha256sum -c -
cd "$kit"
targets=(+Ruliology.CellularAutomata.Rule30ResetFreeStrip)
for dep in "${imports[@]}"; do targets+=("+$dep"); done
lake build "${targets[@]}"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
bin="$(lake env lean --print-prefix)/bin"
cd "$work"
"$bin/lean" -o R037.olean R037.lean
"$bin/lean" -o UniformFive.olean UniformFive.lean
sha256sum {R017,R018,R019,PeriodEcho,Diamond,Pivot,R026,R027,R028,R029,R030,R031,R031Fork,R032,R033,R034,R035,R036,R037,UniformFive}.{lean,olean} > prepared.sha256
bash "$study/prepare_inverse.sh" "$kit" "$work"
printf '%s\n' "$revision" > prepared-kit
"$bin/lean" --version
echo "Baseline prepared at $work"
