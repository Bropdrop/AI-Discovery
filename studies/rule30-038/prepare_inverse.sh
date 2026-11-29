#!/usr/bin/env bash
set -euo pipefail
kit=$(cd "${1:?kit checkout required}" && pwd)
cache=$(cd "${2:?prepared dependency directory required}" && pwd)
source_revision=6289b3b984d26df4885564eced98164cad388bd2
module=Ruliology/CellularAutomata/Rule30InverseSpatialPeriod
source_path=lean/$module.lean
source_url="https://raw.githubusercontent.com/WolframInstitute/Rule30PrizeKit/$source_revision/$source_path"
source_sha=c46f70991e83bc026f55d79f8c186c8988410c33e46eb00a62d33d1b4d03a056
cd "$cache"
if git -C "$kit" cat-file -e "$source_revision:$source_path" 2>/dev/null; then
  git -C "$kit" show "$source_revision:$source_path" >R038Inverse.lean
else
  curl --fail --silent --show-error --location --retry 3 "$source_url" --output R038Inverse.lean
fi
echo "$source_sha  R038Inverse.lean" | sha256sum -c -
cd "$kit"
lake build +Ruliology.CellularAutomata.Rule30Realization +Ruliology.CellularAutomata.Rule30Prize
export LEAN_PATH="$cache:$(lake env printenv LEAN_PATH)"
bin="$(lake env lean --print-prefix)/bin"
export PATH="$bin:$PATH"
cd "$cache"
"$bin/lean" -o R038Inverse.olean R038Inverse.lean
"$bin/leanchecker" R038Inverse
echo 'Pinned auxiliary source replayed by the standalone kernel.'
sha256sum R038Inverse.* > inverse.sha256
sha256sum -c inverse.sha256
