#!/usr/bin/env bash
set -euo pipefail
study=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "${1:?supply a pinned official Rule30PrizeKit checkout}" && pwd)
revision=$(git -C "$kit" rev-parse HEAD)
case "$revision" in
    5fb591588cfa869bfdc47946799b5ddd70a903d1|c8d7315957ec96a071e047e0a793c3cdb93acd54) ;;
    *) echo 'Unknown official kit revision.' >&2; exit 1 ;;
esac
git -C "$kit" diff --quiet HEAD -- Check.lean lean equivalents lean-toolchain
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
helper="$study/../recurrence/assemble.py"
if [[ ! -f "$helper" ]]; then
  helper="$work/assemble.py"
  curl -fsSL https://raw.githubusercontent.com/Bropdrop/AI-Discovery/f10a9170c91cb125b3cf4564ad8ff52233c51e51/studies/rule30-040/recurrence/assemble.py -o "$helper"
fi
echo 'dbb6d4564b4600f94ebe7eb3ce97759978b2b7ae8fbed88e97a20cf373f1ed8f  '"$helper" | sha256sum -c -
printf 'Verification started %s\n' "$(date -u +%FT%TZ)"
printf 'Official kit %s\n' "$revision"
mkdir "$work/sources"
cp "$study"/*.lean "$work/sources/"
for name in GapMorse SampleSchedule; do
  dep="$study/../resistant-east/$name.lean"
  if [[ -f "$dep" ]]; then
    cp "$dep" "$work/sources/$name.lean"
  else
    curl -fsSL "https://raw.githubusercontent.com/Bropdrop/AI-Discovery/4821ac4c1a728f773d98c79b1e164792412da85b/studies/rule30-040/resistant-east/$name.lean" -o "$work/sources/$name.lean"
  fi
done
echo "1af57cd591e71dd0f50a6de48c5b119d25d9f2f4ef806c579b1df69d78836817  $work/sources/GapMorse.lean" | sha256sum -c -
echo "200a31a1bc7bc9facb4c3a8aad13e76c75a63b124c510ec128036afa03ade239  $work/sources/SampleSchedule.lean" | sha256sum -c -
python3 "$helper" "$work/sources" "$work"
cd "$kit"
targets=()
while IFS= read -r dep; do targets+=("+$dep"); done < "$work/imports"
lake build "${targets[@]}"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
bin="$(lake env lean --print-prefix)/bin"
export PATH="$bin:$PATH"
cd "$work"
"$bin/lean" --version
sha256sum Rule30Submission.lean
"$bin/lean" -o Rule30Submission.olean Rule30Submission.lean
args=()
while IFS= read -r name; do args+=(--headline "$name"); done < headlines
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
printf 'Verification finished %s\n' "$(date -u +%FT%TZ)"
