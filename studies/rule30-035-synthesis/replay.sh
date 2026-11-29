#!/usr/bin/env bash
set -euo pipefail
study=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "${1:?supply the pinned official Rule30PrizeKit checkout}" && pwd)
revision=$(git -C "$kit" rev-parse HEAD)
case "$revision" in
  5fb591588cfa869bfdc47946799b5ddd70a903d1|6289b3b984d26df4885564eced98164cad388bd2) ;;
  *) echo 'Unknown official kit revision.' >&2; exit 1 ;;
esac
git -C "$kit" diff --quiet HEAD -- Check.lean lean equivalents lean-toolchain
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [[ -n ${2:-} ]]; then
  cache=$(cd "$2" && pwd)
else
  cache="$work/baseline"
  bash "$study/../rule30-035-threshold/prepare.sh" "$kit" "$cache"
fi
[[ $(cat "$cache/prepared-kit") == "$revision" ]]
echo "Official kit $revision"
(cd "$cache" && sha256sum -c prepared.sha256 &&
  echo 'e4e75b7ce5433e468d42800b65fe9221d597ad1fe3e1bd2c3aadfe83338ac9b2  R034.lean' | sha256sum -c -)
(cd "$study" && sha256sum OnsetControl.lean StripesGap.lean)
cd "$kit"
export LEAN_PATH="$work:$cache:$(lake env printenv LEAN_PATH)"
bin="$(lake env lean --print-prefix)/bin"
export PATH="$bin:$PATH"
cd "$work"
printf 'import R034\n' > Rule30Submission.lean
for part in OnsetControl StripesGap; do
  [[ $(sed -n '/^import /p' "$study/$part.lean") == 'import R034' ]]
  printf '\n' >> Rule30Submission.lean
  sed '/^import /d' "$study/$part.lean" >> Rule30Submission.lean
  printf '\n' >> Rule30Submission.lean
done
"$bin/lean" --version
sha256sum Rule30Submission.lean
"$bin/lean" -o Rule30Submission.olean Rule30Submission.lean
claims=(OnsetControl.isolated OnsetControl.prescribed StripesGap.odd_avoids StripesGap.all_boxes StripesGap.no_successive StripesGap.clock StripesGap.five_gap)
args=()
for claim in "${claims[@]}"; do args+=(--headline "Rule30Submission.$claim"); done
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
