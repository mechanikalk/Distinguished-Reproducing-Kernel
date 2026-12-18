import RHHeightData
import Model

/- Additional historical proof terms for the two omission tests.
   This loader runs only while elaborating the separate package.
   The final audit replays the terms without the loader. -/
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd do
  let names := (← IO.FS.readFile "frame.names").splitOn "\n"
  let (data, _) ← readModuleData "frame"
  unless data.imports.isEmpty && data.entries.isEmpty && data.extraConstNames.isEmpty &&
      !data.isModule && data.constants.size == 3788 &&
      data.constNames == data.constants.map ConstantInfo.name &&
      data.constNames.toList.map Name.toString == names do
    throwError "Unexpected frame data"
  let base ← getEnv
  let mut added : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    let n := c.name
    if c.isAxiom || c.isUnsafe || c.isPartial || n == `sorryAx ||
        n.toString.startsWith "Mathlib" || n.toString.startsWith "Drk" then
      throwError "Forbidden {n}"
    if let .quotInfo _ := c then throwError "Quotient primitive {n}"
    if let some d := base.checked.get.find? n then
      unless c.levelParams == d.levelParams && c.type == d.type && c.value? true == d.value? true do
        throwError s!"Conflicting declaration {n}"
    else
      added := added.insert n c
  let mut env ← Environment.replay added base
  for n in data.constNames do
    let mut p := n.getPrefix
    while !p.isAnonymous do
      env := env.registerNamespace p
      p := p.getPrefix
  setEnv env
  IO.println s!"Frame: {added.size} additional checked declarations"
