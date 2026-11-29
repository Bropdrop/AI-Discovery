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
(cd "$cache" && sha256sum -c prepared.sha256 &&
  echo '72e264e882c1eeeb291b1a29b7e427b7285d0bffb0748d08db68d4ac87d012a5  R026.lean' | sha256sum -c - &&
  echo 'a78995328a152079e4b5a28c05ca6b2b87a6a03fab9fd167003e9f9628f3685e  R027.lean' | sha256sum -c - &&
  echo 'ba6362b751b58923f160551837429ccfbca221a2862762ea9423919c26f21968  R028.lean' | sha256sum -c - &&
  echo '7f6457dae09d19371db4153977ce2b7cf4552f035734a613b97bc8de746c25c1  R029.lean' | sha256sum -c - &&
  echo 'c5ca65310fb7773d072f592c4f0b82f3165b27baf0de083bb26e3c86ef9fb9ac  R030.lean' | sha256sum -c -)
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
    raise SystemExit("Missing RULE30-031 theorem sources")
# These modules were assembled into R026 through R030 or are explicit dependencies of R026.
archived = {p.stem for p in (study.parent / "rule30-026").glob("*.lean")}
archived.update(p.stem for p in (study.parent / "rule30-027").glob("*.lean"))
archived.update(p.stem for p in (study.parent / "rule30-028").glob("*.lean"))
archived.update(p.stem for p in (study.parent / "rule30-029").glob("*.lean"))
archived.update(p.stem for p in (study.parent / "rule30-030").glob("*.lean"))
archived.update(("R030", "R029", "R028", "R027", "Diamond", "Pivot", "PeriodEcho", "R017", "R018", "R019", "R026"))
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
headers = "".join("import " + name + "\n" for name in ["R030", *imports])
combined = [headers]
names = []
for module in order:
    body = bodies[module]
    combined.append("\n" + body + "\n")
    namespace, = re.findall(r"^namespace (Rule30Submission\.[\w.]+)\s*$", body, re.M)
    names.extend(namespace + "." + name for name in
                 re.findall(r"^(?:@\[[^\n]*\]\s*)?(?:theorem|lemma)\s+([^\s(:]+)", body, re.M))
    print(sha256((study / (module + ".lean")).read_bytes()).hexdigest(), module + ".lean")
if not names or len(set(names)) != len(names):
    raise ValueError("Missing or duplicate claim headline")
Path("Rule30Submission.lean").write_text("".join(combined))
Path("headlines").write_text("".join(name + "\n" for name in names))
PY
cd "$kit"
targets=()
while IFS= read -r dep; do
  case "$dep" in Lean|Lean.*|Init|Init.*|Std|Std.*) continue ;; esac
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
python3 "$study/../rule30-025/controls.py" | diff - "$study/../rule30-025/evidence/controls.log"
python3 "$study/../rule30-027/controls.py"
python3 "$study/../rule30-028/controls.py"
python3 "$study/../rule30-029/controls.py"
python3 "$study/../rule30-030/controls.py"
python3 "$study/controls.py"
echo 'Direct nonlinear controls reproduced.'
