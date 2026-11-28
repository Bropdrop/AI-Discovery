import Lean
import MixedCRT
import BoundedDFAComparison
import FiniteExceptionDFA
import ReachableStateBound
import CanonicalMixedDecision

open Lean Elab Command in
run_cmd do
  let modules : List String := ["MixedCRT", "BoundedDFAComparison", "FiniteExceptionDFA", "ReachableStateBound", "CanonicalMixedDecision"]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let mut checked := 0
  let mut results : Array String := #[]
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
      results := results.push s!"{owner} | {name} | {axioms}"
      checked := checked + 1
    | _ => pure ()
  for owner in modules do
    unless seen.contains owner do throwError "no theorem audited for {owner}"
  for row in results.qsort (fun a b => a < b) do
    IO.println row
  IO.println s!"Transitive axiom allowlist passed for {checked} project theorems."
