"""Generate the transitive allowlist check used by the governed-discovery verifier."""
def write_audit(destination, modules):
    quoted=", ".join('"' + m + '"' for m in modules)
    body = '''
open Lean Elab Command in
run_cmd do
  let modules : List String := [MODULE_LIST]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut checked := 0
  let mut seen : Array String := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !modules.contains owner.toString then continue
    match info with
    | .axiomInfo _ => throwError "custom axiom {name} in {owner}"
    | .thmInfo _ =>
      let axioms ← Lean.collectAxioms name
      for ax in axioms do
        unless allowed.contains ax do
          throwError "forbidden axiom {ax} in {owner}.{name}"
      unless seen.contains owner.toString do
        seen := seen.push owner.toString
      checked := checked + 1
    | _ => pure ()
  for owner in modules do
    unless seen.contains owner do throwError "no theorem audited for {owner}"
  IO.println s!"Transitive axiom allowlist passed for {checked} project theorems."
'''
    destination.write_text("import Lean\n"+"".join("import "+m+"\n" for m in modules)+
                           body.replace("MODULE_LIST",quoted))

