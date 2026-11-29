#!/usr/bin/env bash
# Replay the exact archived 025 through 030 sources with one prepared, pinned kit.
set -euo pipefail
study=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "${1:?give a pinned kit checkout}" && pwd)
cache=$(cd "${2:?give the verified cache produced by prepare.sh}" && pwd)
revision=$(git -C "$kit" rev-parse HEAD)
case "$revision" in
  5fb591588cfa869bfdc47946799b5ddd70a903d1|6289b3b984d26df4885564eced98164cad388bd2) ;;
  *) echo 'Unsupported official kit revision.' >&2; exit 1 ;;
esac
git -C "$kit" diff --quiet HEAD -- Check.lean lean equivalents lean-toolchain
[[ $(cat "$cache/prepared-kit") == "$revision" ]]
(cd "$cache" && sha256sum -c prepared.sha256)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$kit"
bin="$(lake env lean --print-prefix)/bin"
export PATH="$bin:$PATH" LEAN_PATH="$work:$cache:$(lake env printenv LEAN_PATH)"
cd "$work"
echo "Independent lineage replay with official kit $revision"
"$bin/lean" --version
# The original 025 study preceded the curriculum of aggregate imports; rebuild
# its original bytes against its three pinned and already-checked ancestors.
cat > R025.lean <<'LEAN'
import R019
import Mathlib.GroupTheory.OrderOfElement
import Ruliology.CellularAutomata.Rule30Window
import Ruliology.CellularAutomata.Rule30Diagonals
LEAN
for part in Clock WhiteCut Pivot PeriodEcho Diamond Obstruction; do
  sed '/^import /d' "$study/../rule30-025/$part.lean" >> R025.lean
done
echo '3dad2dfd672fbadb5a616b8c42dba5a930dd34959c897d76061bd676435589f3  R025.lean' | sha256sum -c -
"$bin/lean" -o R025.olean R025.lean
cat "$kit/Check.lean" > Audit.lean
cat >>Audit.lean <<'LEAN'

open Lean in
#eval show IO Unit from do
  let some moduleName ← IO.getEnv "RULE30_LINEAGE_MODULE" | throw (IO.userError "Missing module")
  let (env, decls) ← Rule30Check.replayModule (.str .anonymous moduleName)
  let mut used : Array Name := #[]
  for (name, ci) in decls.toArray do
    if ci matches .axiomInfo _ then throw (IO.userError s!"Local axiom: {name}")
    for ax in Rule30Check.axiomsOf env name do
      unless Rule30Check.standardAxioms.contains ax do
        throw (IO.userError s!"Nonstandard axiom {ax} in {name}")
      unless used.contains ax do used := used.push ax
  IO.println s!"{moduleName}: all {decls.size} local declarations passed transitive axiom audit. Union: {used.qsort Name.lt}"
LEAN
for phase in 025 026 027 028 029 030; do
  module="R$phase"
  source="$cache/$module.lean"
  [[ "$phase" != 025 ]] || source="$work/$module.lean"
  python3 - "$source" "$study/../rule30-$phase/evidence/current.log" <<'PY'
from hashlib import sha256
from pathlib import Path
import json, re, sys
source, record = map(Path, sys.argv[1:])
archived = record.read_text()
digest, = re.findall(r"^([a-f0-9]{64})  Rule30Submission.lean$", archived, re.M)
assert sha256(source.read_bytes()).hexdigest() == digest
check, = [json.loads(s) for s in archived.splitlines() if s.startswith('{"claim":')]
assert check["verdict"] == "pass"
Path("headlines").write_text("".join(h["name"] + "\n" for h in check["headlines"]))
print(source.name, "exact historical SHA-256", digest)
PY
  args=()
  while read -r name; do args+=(--headline "$name"); done < headlines
  "$bin/lean" --run "$kit/Check.lean" "$module" --claim partial "${args[@]}" > checker.log
  python3 - "$module" <<'PY'
from pathlib import Path
import json,sys
d, = [json.loads(s) for s in Path("checker.log").read_text().splitlines() if s.startswith('{"claim":')]
assert d["claim"] == "partial" and d["verdict"] == "pass" and not d["newAxioms"] and d["replay"]["ok"]
assert all(h["ok"] for h in d["headlines"])
print(sys.argv[1], "official partial checker passed;", len(d["headlines"]), "headlines;", d["replay"]["constants"], "replayed declarations")
PY
  "$bin/leanchecker" "$module"
  echo "$module standalone kernel replay passed."
  RULE30_LINEAGE_MODULE="$module" "$bin/lean" Audit.lean
done
python3 "$study/../rule30-025/controls.py" | tee controls025.log
diff controls025.log "$study/../rule30-025/evidence/controls.log"
python3 "$study/../rule30-027/controls.py"
python3 "$study/../rule30-028/controls.py"
python3 "$study/../rule30-029/controls.py"
python3 "$study/../rule30-030/controls.py"
python3 "$study/controls.py"
echo 'All six exact historical modules and their direct controls replayed.'
