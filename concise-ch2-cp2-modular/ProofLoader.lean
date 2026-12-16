import Lean.Replay
import Lean.Elab.Command
import Lean.Namespace
import Lean.Util.FoldConsts

/- Proof data are used only for the modules selected by the manifest.
   Final replay takes place in a fresh kernel without this loader. -/
namespace ProofLoader
open Lean Elab Command

def load (sectionName : String) : CommandElabM Unit := do
  let names := (← IO.FS.readFile (sectionName ++ ".names")).splitOn "\n"
  let mut want : Std.HashSet String := {}
  for name in names do want := want.insert name
  let (data, _) ← readModuleData "proofs"
  unless data.imports.isEmpty && data.entries.isEmpty && data.extraConstNames.isEmpty &&
      !data.isModule && data.constants.size == 5901 &&
      data.constNames == data.constants.map ConstantInfo.name do
    throwError "Unexpected predecessor data"
  let base ← getEnv
  let mut added : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    let n := c.name
    unless want.contains n.toString do continue
    want := want.erase n.toString
    if c.isAxiom || c.isUnsafe || c.isPartial || n == `sorryAx ||
        n.toString.startsWith "Mathlib" || n.toString.startsWith "Drk" then
      throwError s!"Forbidden {n}"
    if let .quotInfo _ := c then throwError "Quotient primitive"
    if let some d := base.checked.get.find? n then
      unless c.levelParams == d.levelParams && c.type == d.type && c.value? true == d.value? true do
        throwError s!"Conflicting declaration {n}"
    else
      added := added.insert n c
  unless want.isEmpty do throwError s!"Missing predecessor entries {want.toList}"
  let mut env ← Environment.replay added base
  let mut seen : NameSet := {}
  for (n, _) in added.toList do
    let mut p := n.getPrefix
    while !p.isAnonymous && !seen.contains p do
      seen := seen.insert p
      env := env.registerNamespace p
      p := p.getPrefix
  setEnv env
  IO.println s!"{sectionName}: {added.size} checked suppliers, {names.length} on list"

end ProofLoader
