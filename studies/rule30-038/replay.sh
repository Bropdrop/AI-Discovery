#!/usr/bin/env bash
set -euo pipefail
study=$(cd "$(dirname "$0")" && pwd)
kit=$(cd "${1:?supply one of the pinned official Rule30PrizeKit checkouts}" && pwd)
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
  bash "$study/prepare.sh" "$kit" "$cache"
fi
[[ $(cat "$cache/prepared-kit") == "$revision" ]]
(cd "$cache" && sha256sum -c prepared.sha256 && sha256sum -c inverse.sha256 &&
  echo '84d99870610330014fc18575e31a8ead6f6936e6940a486e322dc9f7565d2af5  R037.lean' | sha256sum -c - &&
  echo '01ec039d2422978d89b296778ffb95495158fa2a4988b21b9e0b407e4032ef2b  UniformFive.lean' | sha256sum -c -)
echo "Official kit $revision"
cd "$work"
python3 - "$study" <<'PY'
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import re
import sys

study = Path(sys.argv[1])
texts = {p.stem: p.read_text() for p in sorted(study.glob("*.lean"))}
if not texts:
    raise SystemExit("Missing RULE30-038 theorem sources")
# These modules were assembled into R026 through R031 or are explicit dependencies of R026.
archived = {p.stem for p in (study.parent / "rule30-026").glob("*.lean")}
archived.update(p.stem for p in (study.parent / "rule30-027").glob("*.lean"))
archived.update(p.stem for p in (study.parent / "rule30-028").glob("*.lean"))
archived.update(p.stem for p in (study.parent / "rule30-029").glob("*.lean"))
archived.update(p.stem for p in (study.parent / "rule30-030").glob("*.lean"))
archived.update(p.stem for p in (study.parent / "rule30-031").glob("*.lean"))
archived.update("PopulationFront PopulationSelect PullbackStrip ReturningObserver ReservoirBranch ReservoirCount Population WestLift RecurrentComponent ReservoirPhase RichImage RichReturn LiftedFork".split())
archived.update(p.stem for p in (study.parent / "rule30-032").glob("*.lean"))
archived.update(p.stem for p in (study.parent / "rule30-033").glob("*.lean"))
archived.update(p.stem for p in (study.parent / "rule30-034").glob("*.lean"))
archived.update(p.stem for p in (study.parent / "rule30-035").glob("*.lean"))
archived.update(p.stem for p in (study.parent / "rule30-036").glob("*.lean"))
archived.update(p.stem for p in (study.parent / "rule30-037").glob("*.lean"))
archived.update(("R037", "R036", "R035", "R034", "R033", "R032", "R031Fork", "R031", "R030", "R029", "R028", "R027", "Diamond", "Pivot", "PeriodEcho", "R017", "R018", "R019", "R026"))
dependency = {}
external = set()
bodies = {}
for module, source in texts.items():
    dependencies = []
    body = []
    for line in source.splitlines(keepends=True):
        match = re.fullmatch(r"import\s+([\w.]+)\s*(?:--[^\n]*)?\n?", line)
        if not match:
            if line.startswith("import "):
                raise ValueError(f"Unrecognized import in {module}: {line!r}")
            body.append(line)
            continue
        name = match.group(1)
        if name == "Ruliology.CellularAutomata.Rule30InverseSpatialPeriod":
            # Byte-identical pinned upstream source. This newer official module is
            # built under a flat module name to avoid shadowing either kit.
            name = "R038Inverse"
        if name in texts:
            dependencies.append(name)
        elif name not in archived:
            external.add(name)
    dependency[module] = dependencies
    bodies[module] = "".join(body)
order = list(TopologicalSorter(dependency).static_order())
print("Module order", " ".join(order))
imports = sorted(external)
Path("imports").write_text("".join(name + "\n" for name in imports))
headers = "".join("import " + name + "\n" for name in ["R037", *imports])
combined = [headers]
names = []
for module in order:
    body = bodies[module]
    combined.append("\n" + body + "\n")
    namespace, = re.findall(r"^namespace (Rule30Submission\.[\w.]+)\s*$", body, re.M)
    names.extend(namespace + "." + name for name in
                 re.findall(r"^(?:@\[[^\n]*\]\s*)?(?:theorem|lemma)\s+([^\s(:]+)", body, re.M))
    print(sha256((study / (module + ".lean")).read_bytes()).hexdigest(), module + ".lean")
# The kit requires every advertised headline to have no universe parameters.
# Both general counting theorems stay in the module and are replayed and audited.
# ReturnCount.actual and PulseMass.fraction are the concrete counting endpoints.
generic = {"Rule30Submission.Fiber.grouped", "Rule30Submission.VacuumCount.vacuum"}
if not generic.issubset(names):
    raise ValueError("Missing generic counting proofs")
names = [name for name in names if name not in generic]
print("Generic counting proofs included in full replay; official headlines use the concrete Rule 30 instances.")
if not names or len(set(names)) != len(names):
    raise ValueError("Missing or duplicate claim headline")
Path("Rule30Submission.lean").write_text("".join(combined))
Path("headlines").write_text("".join(name + "\n" for name in names))
PY
cd "$kit"
targets=()
while IFS= read -r dep; do
  case "$dep" in R038Inverse|UniformFive|Lean|Lean.*|Init|Init.*|Std|Std.*) continue ;; esac
  targets+=("+$dep")
done < "$work/imports"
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
if [[ -f "$study/controls.py" ]]; then python3 -B "$study/controls.py"; fi
