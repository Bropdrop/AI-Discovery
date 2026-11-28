import Lean
import Lean.Util.FoldConsts

open Lean
/-- Read the full local constants, including private theorem proof bodies, as in the kit. -/
unsafe def main (_args : List String) : IO Unit := do
  let file : System.FilePath := "Rule30Submission.olean"
  let mut files := #[file]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let extra := level.adjustFileName file
    if ← extra.pathExists then files := files.push extra
  let parts ← readModuleDataParts files
  let some (part, _) := parts.back? | throw (IO.userError "empty module")
  let localNames := NameSet.ofList part.constNames.toList
  let mut nodes := #[]
  for name in part.constNames, info in part.constants do
    let deps := info.getUsedConstantsAsSet.toList.filter (fun n => localNames.contains n)
    nodes := nodes.push (Json.mkObj [("name", toJson name.toString),
      ("theorem", toJson (info matches .thmInfo _)),
      ("uses", toJson (deps.map Name.toString).mergeSort)])
  IO.println (Json.arr nodes).compress
