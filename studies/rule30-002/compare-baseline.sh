#!/usr/bin/env bash
# Run replay.sh first to build dependencies in the named kit checkout.
set -euo pipefail
study_dir=$(cd "$(dirname "$0")" && pwd)
kit_dir=$(cd "${1:?supply the pinned kit checkout}" && pwd)
cd "$kit_dir"
test "$(git rev-parse HEAD)" = 5fb591588cfa869bfdc47946799b5ddd70a903d1
export LEAN_PATH=$(lake env printenv LEAN_PATH)
compiler=$(lake env lean --print-prefix)/bin/lean
export PATH="$(dirname "$compiler"):$PATH"
scratch_dir=$(mktemp -d)
trap 'rm -rf "$scratch_dir"' EXIT
cd "$scratch_dir"
mkdir old new
cp "$study_dir/../rule30-001/Rule30Submission.lean" old/
cat old/Rule30Submission.lean > new/Rule30Submission.lean
tail -n +2 "$study_dir/Structural.lean" >> new/Rule30Submission.lean
for variant in old new; do
  (cd "$variant" && "$compiler" -o Rule30Submission.olean Rule30Submission.lean)
done
cat "$kit_dir/Check.lean" > Compare.lean
cat >> Compare.lean <<'LEAN'

open Lean in
#eval do
  let root ← IO.currentDir
  let path ← searchPathRef.get
  searchPathRef.set ((root / "old") :: path)
  let (oldEnv, old) ← Rule30Check.replayModule `Rule30Submission
  searchPathRef.set ((root / "new") :: path)
  let (newEnv, updated) ← Rule30Check.replayModule `Rule30Submission
  unless old.size == 127 && updated.size > old.size do
    throw <| IO.userError s!"Unexpected module sizes {old.size}, {updated.size}"
  for (name, before) in old.toArray.qsort (fun a b => Name.lt a.1 b.1) do
    let some after := updated.get? name | throw <| IO.userError s!"Missing {name}"
    let axioms := (Rule30Check.axiomsOf oldEnv name).qsort Name.lt
    unless Rule30Check.kindOf before == Rule30Check.kindOf after &&
           before.levelParams == after.levelParams && before.type == after.type &&
           before.value? true == after.value? true &&
           axioms == (Rule30Check.axiomsOf newEnv name).qsort Name.lt do
      throw <| IO.userError s!"Changed kernel declaration {name}"
    IO.println s!"preserved {name} {axioms}"
  IO.println s!"Compared all {old.size} baseline declarations against the {updated.size}-declaration module."
LEAN
"$compiler" Compare.lean
