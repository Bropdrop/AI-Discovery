#!/usr/bin/env bash
# Compile in a fresh directory against the pinned full Wolfram kit and Mathlib.
set -euo pipefail
study=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "${1:?supply a pinned Rule30PrizeKit checkout}" && pwd)
pin=5fb591588cfa869bfdc47946799b5ddd70a903d1
test "$(git -C "$kit" rev-parse HEAD)" = "$pin"
git -C "$kit" diff --quiet HEAD -- Check.lean lean lean-toolchain lake-manifest.json
test "$(cat "$kit/lean-toolchain")" = leanprover/lean4:v4.35.0
refined="$study/../rule30-009-refinement"
previous="$study/../rule30-009"
baseline="$study/../rule30-007/Rule30Submission.lean"
basehash=fe2e3f59125a87a28791181700c65c4ce8013a4ee6c3ef75951b780d04cabe2e
test "$(sha256sum "$baseline" | cut -d' ' -f1)" = "$basehash"
test "$(head -1 "$previous/Parity.lean")" = "import Base008"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$kit"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
git diff --quiet HEAD -- equivalents Rule30PrizeKit.lean
mapfile -t deps < <(awk '/^import /{print "+" $2}' "$baseline")
lake build "${deps[@]}" +Ruliology.CellularAutomata.Rule30FiniteDiagonals
kit_path="$(lake env printenv LEAN_PATH)"
compiler="$(lake env lean --print-prefix)/bin/lean"
"$compiler" --version | tee "$work/version"
grep -q 'version 4.35.0,.*eb6cafb7290e8bd5f2937522d8d804f58f02bafc' "$work/version"
export PATH="$(dirname "$compiler"):$PATH"
export LEAN_PATH="$work:$kit_path"
cd "$work"
cat "$baseline" > Base008.src
tail -n +2 "$study/../rule30-008/Extension.lean" >> Base008.src
test "$(sha256sum Base008.src | cut -d' ' -f1)" = 971b2e32466098fafb1a106918ce66a084777963c54c6cd0dd08609996e0927d
awk '/^import / && $2 != "Base008"' "$previous/Parity.lean" > Rule30Submission.lean
cat Base008.src >> Rule30Submission.lean
awk '!/^import /' "$previous/Parity.lean" >> Rule30Submission.lean
test "$(sha256sum Rule30Submission.lean | cut -d' ' -f1)" = 7c4d32d07b8b63829ceb132d4fab63747000b257e02e1165352356b79646481f
test "$(head -1 "$refined/Refinement.lean")" = "import Base009"
tail -n +2 "$refined/Refinement.lean" >> Rule30Submission.lean
test "$(sha256sum Rule30Submission.lean | cut -d' ' -f1)" = 461ee8121c220656066850c5fbebe525119b0b04b0353dc387331ae251edb9b9
test "$(head -1 "$study/../rule30-009-collective/Collective.lean")" = "import Refinement"
tail -n +2 "$study/../rule30-009-collective/Collective.lean" >> Rule30Submission.lean
test "$(sha256sum Rule30Submission.lean | cut -d' ' -f1)" = 9f0ffe4eab7aaf24f72dd02bcfa71ec7201f0e22d2745854f2fea28bb037bfe0
test "$(head -1 "$study/../rule30-009-scaling/Scaling.lean")" = "import Collective"
tail -n +2 "$study/../rule30-009-scaling/Scaling.lean" >> Rule30Submission.lean
test "$(head -1 "$study/../rule30-009-scaling/Edge.lean")" = "import Scaling"
tail -n +2 "$study/../rule30-009-scaling/Edge.lean" >> Rule30Submission.lean
test "$(sha256sum Rule30Submission.lean | cut -d' ' -f1)" = 15ab9ec16fb7a0d69421e0d42f0b72b78bef6ea568889491ebcf9cb40f9d5d91
tail -n +2 "$study/../rule30-009-barriers/Barriers.lean" >> Rule30Submission.lean
test "$(sha256sum Rule30Submission.lean | cut -d' ' -f1)" = 3564031b6b65306f00683c5c3ad689d48b54b1da9b34082f050611ff94147460
test "$(head -1 "$study/Deficit.lean")" = "import Barriers"
tail -n +2 "$study/Deficit.lean" >> Rule30Submission.lean
sha256sum Rule30Submission.lean
"$compiler" -o Rule30Submission.olean Rule30Submission.lean
args=()
while IFS= read -r name; do args+=(--headline "Rule30Submission.Deficit.$name"); done < "$study/headlines.txt"
"$compiler" --run "$kit/Check.lean" Rule30Submission --claim partial "${args[@]}"
"$(dirname "$compiler")/leanchecker" Rule30Submission
echo 'Standalone leanchecker passed.'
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
"$compiler" Audit.lean
python3 "$previous/controls.py" | diff - "$previous/evidence/controls.json"
echo 'Independent gate-strip and adjacent-black source cone controls reproduced.'
"$compiler" --run "$previous/DependencyIndex.lean" > "$work/graph.json"
if [[ -n "${2:-}" ]]; then
  cp "$work/graph.json" "$2"
else
  cmp "$study/evidence/dependencies.json" "$work/graph.json"
fi
echo 'Assembly dependency index reproduced.'
python3 "$refined/classify.py" --self-test | diff - "$refined/evidence/classifier-control.log"
python3 "$refined/frame_controls.py" | diff - "$refined/evidence/frame-controls.json"
echo 'Diagonal classifier and moving-frame packet controls reproduced.'
python3 "$study/../rule30-009-scaling/probe.py" | diff - "$study/../rule30-009-scaling/controls.json"
echo "Sparse scaling controls reproduced."
python3 "$study/../rule30-009-scaling/checkpoint.py"
python3 "$study/../rule30-009-scaling/check_cross.py"
echo "Mask barrier proofs and controls reproduced."
python3 "$study/controls.py"
echo "Deficit path controls reproduced."
