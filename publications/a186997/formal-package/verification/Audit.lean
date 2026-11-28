import Lean
import A186997

open Lean Elab Command in
run_cmd do
  let modules : List String := ["HannaCoefficientValuation", "A186997Arithmetic",
    "A186997Dominance", "A186997LogDerivative", "A186997Series", "A186997Resolution", "A186997"]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut seen := #[]
  let mut results : Array String := #[]
  for (name, info) in env.constants.toList do
    let some moduleId := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[moduleId]!.toString
    if !modules.contains moduleName then continue
    match info with
    | .axiomInfo _ => throwError "Custom axiom {name} in {moduleName}"
    | .thmInfo _ =>
      let axioms ← Lean.collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError "Unapproved axiom {axiomName} in {name}"
      if !seen.contains moduleName then seen := seen.push moduleName
      results := results.push s!"{name} | {axioms}"
    | _ => pure ()
  for moduleName in modules do
    unless seen.contains moduleName do throwError "No theorem audited in {moduleName}"
  for line in results.qsort (· < ·) do IO.println line
  IO.println s!"Transitive axiom audit passed for {results.size} theorem declarations."
