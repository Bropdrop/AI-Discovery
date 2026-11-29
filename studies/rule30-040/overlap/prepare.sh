#!/usr/bin/env bash
set -euo pipefail
study=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "${1:?supply a pinned official checkout}" && pwd)
mkdir -p "${2:?supply an empty dependency cache directory}"
cache=$(cd "$2" && pwd)
[[ -z $(ls -A "$cache") ]] || { echo 'Preparation requires an empty cache.' >&2; exit 1; }
revision=$(git -C "$kit" rev-parse HEAD)
case "$revision" in
    5fb591588cfa869bfdc47946799b5ddd70a903d1|6289b3b984d26df4885564eced98164cad388bd2) ;;
    *) echo 'Unknown official kit revision.' >&2; exit 1 ;;
esac
git -C "$kit" diff --quiet HEAD -- Check.lean lean equivalents lean-toolchain
if [[ -n ${3:-} ]]; then
    old=$(cd "$3" && pwd)
    [[ $(cat "$old/prepared-kit") == "$revision" ]]
    (cd "$old" && sha256sum --quiet -c prepared.sha256)
    cp "$old"/*.{lean,olean} "$cache/"
else
    bash "$study/../prepare.sh" "$kit" "$cache"
fi
(cd "$cache" && echo 'f4f07f95a13c1ae2ac026d0af1e54b0a512626c35dc3f019e382fe43a7e5fd9f  R039.lean' | sha256sum -c -)
# Recreate the exact frozen 040 timing source as an import for this addendum.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
parent=$(cd "$study/.." && pwd)
python3 "$parent/assemble.py" "$parent" "$tmp"
cp "$tmp/Rule30Submission.lean" "$cache/R040.lean"
(cd "$cache" && echo '798d77a5b1ce188ac212ec1ba7f53a02e6eea4378674a75caa059b75460c035d  R040.lean' | sha256sum -c -)
cd "$kit"
targets=()
while IFS= read -r dep; do
    case "$dep" in R031Fork|R033|R039|Lean|Lean.*|Init|Init.*|Std|Std.*) continue ;; esac
    targets+=("+$dep")
done <"$tmp/imports"
if ((${#targets[@]})); then lake build "${targets[@]}"; fi
export LEAN_PATH="$cache:$(lake env printenv LEAN_PATH)"
bin="$(lake env lean --print-prefix)/bin"
cd "$cache"
"$bin/lean" -o R040.olean R040.lean
sha256sum {R017,R018,R019,PeriodEcho,Diamond,Pivot,R026,R027,R028,R029,R030,R031,R031Fork,R032,R033,R039,R040}.{lean,olean} > prepared.sha256
printf '%s\n' "$revision" > prepared-kit
"$bin/lean" --version
printf 'Baseline prepared at %s\n' "$cache"
