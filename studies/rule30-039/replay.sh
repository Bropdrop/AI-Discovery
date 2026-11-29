#!/usr/bin/env bash
set -euo pipefail
study=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "${1:?supply a pinned official Rule30PrizeKit checkout}" && pwd)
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
    bash "$study/../rule30-032/prepare.sh" "$kit" "$cache"
fi
[[ $(cat "$cache/prepared-kit") == "$revision" ]]
(cd "$cache" && sha256sum -c prepared.sha256 --quiet &&
 echo 'edcfb6bc962c5f6a10d48b1afe4e88b7d7f1f70104bf7815ee4092176f922ff7  R031Fork.lean' | sha256sum -c -)
cd "$work"
printf 'Verification started %s\n' "$(date -u +%FT%TZ)"
printf 'Official kit %s\n' "$revision"
python3 "$study/assemble.py" "$study" "$work"
cd "$kit"
targets=()
while IFS= read -r dep; do
    case "$dep" in R031Fork|Lean|Lean.*|Init|Init.*|Std|Std.*) continue ;; esac
    targets+=("+$dep")
done <"$work/imports"
if ((${#targets[@]})); then lake build "${targets[@]}"; fi
export LEAN_PATH="$work:$cache:$(lake env printenv LEAN_PATH)"
bin="$(lake env lean --print-prefix)/bin"
export PATH="$bin:$PATH"
cd "$work"
"$bin/lean" --version
sha256sum Rule30Submission.lean
"$bin/lean" -o Rule30Submission.olean Rule30Submission.lean
args=()
while IFS= read -r name; do args+=(--headline "$name"); done <headlines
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
for control in strip_controls grammar_controls; do
    python3 -B "$study/$control.py" > "$work/$control.json"
    cmp "$work/$control.json" "$study/$control.json"
    printf 'Reproduced %s evidence byte for byte.\n' "$control"
done
python3 -B "$study/symbolic.py"
printf 'Verification finished %s\n' "$(date -u +%FT%TZ)"
