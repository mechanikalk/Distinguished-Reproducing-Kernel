import Lean.Replay
import Lean.Elab.Command
import Lean.Namespace

/- Elaboration adapter only. The mathematical modules see these names through
   Basis. Replay starts again with no imports, no loader and trust level zero. -/
open Lean Elab Command in
run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Use the official Lean 4.29.1 release"
  let (data, _) ← readModuleData "terms"
  unless data.constants.size == 6527 && data.imports.isEmpty && data.entries.isEmpty && data.extraConstNames.isEmpty &&
      !data.isModule && data.constNames == data.constants.map ConstantInfo.name do
    throwError "Invalid proof archive"
  let base ← getEnv
  let mut added : Std.HashMap Name ConstantInfo := {}
  let mut listed : NameSet := {}
  for c in data.constants do
    let n := c.name
    if listed.contains n || c.isAxiom || c.isUnsafe || c.isPartial || n == `sorryAx ||
        n.toString.startsWith "Mathlib" then throwError s!"Forbidden or duplicate declaration {n}"
    listed := listed.insert n
    if let .quotInfo _ := c then throwError "Quotient primitive"
    if let some d := base.checked.get.find? n then
      unless c.levelParams == d.levelParams && c.type == d.type && c.value? true == d.value? true do
        throwError s!"Conflicting declaration {n}"
    else
      added := added.insert n c
  let mut env ← Environment.replay added base
  let mut seen : NameSet := {}
  for n in added.keys do
    let mut p := n.getPrefix
    while !p.isAnonymous && !seen.contains p do
      seen := seen.insert p
      env := env.registerNamespace p
      p := p.getPrefix
  setEnv env
