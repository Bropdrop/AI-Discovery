#!/usr/bin/env bash
set -euo pipefail
study=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "${1:?supply an official kit checkout}" && pwd)
revision=$(git -C "$kit" rev-parse HEAD)
case "$revision" in
  6289b3b984d26df4885564eced98164cad388bd2|c8d7315957ec96a071e047e0a793c3cdb93acd54) ;;
  *) echo 'Unqualified kit revision' >&2; exit 1 ;;
esac
git -C "$kit" diff --quiet HEAD -- Check.lean lean lean-toolchain
python3 "$study/assemble.py"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$study/Rule30Submission.lean" "$work/Rule30Submission.lean"
printf 'Official kit %s\n' "$revision"
printf 'Verification started %s\n' "$(date -u +%FT%TZ)"
cd "$kit/lean"
lake build Ruliology.CellularAutomata.Rule30Prize Ruliology.CellularAutomata.Rule30Realization
bin="$(lake env lean --print-prefix)/bin"
export PATH="$bin:$PATH"
export LEAN_PATH="$work:$kit/lean/.lake/build/lib/lean"
cd "$work"
"$bin/lean" --version
"$bin/lean" -o Rule30Submission.olean Rule30Submission.lean
"$bin/lean" --run "$kit/Check.lean" Rule30Submission --claim partial \
  --headline Rule30Submission.CheckerboardErosionControl.exact_erosion \
  --headline Rule30Submission.CheckerboardErosionControl.arbitrary_growth_then_four
"$bin/leanchecker" Rule30Submission
echo 'Standalone kernel replay passed.'
cp "$kit/Check.lean" Audit.lean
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
set +e
"$bin/lean" --run "$kit/Check.lean" Rule30Submission --claim problem1 > complete.json
complete_status=$?
set -e
if [[ $complete_status != 1 ]]; then
  printf 'Unexpected complete-claim checker exit: %s\n' "$complete_status" >&2
  exit 1
fi
python3 - <<'PY'
import json
from pathlib import Path
objects = [json.loads(line) for line in Path('complete.json').read_text().splitlines()
           if line.startswith('{')]
assert len(objects) == 1
result = objects[0]
assert result['replay']['ok']
assert result['verifiedTargets'] == []
assert result['verdict'] == 'fail'
assert result['reasons'] == ['the claimed target problem1 did not verify']
print('Complete-claim negative control: no prize target verified.')
PY
printf 'Verification finished %s\n' "$(date -u +%FT%TZ)"
