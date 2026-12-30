import Lean

/- Export only the missing transitive dependencies of the historical results.
   Skip existing declarations by name. The consuming kernel will check every
   retained term against the actual declarations in the signed base. -/
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 8192

run_cmd do
  let mut pool : Std.HashMap Name ConstantInfo := {}
  for file in (← IO.FS.readFile "height.modules").splitOn "\n" do
    let (raw,_) ← readModuleData file
    for c in raw.constants do pool := pool.insert c.name c
  let mut prior : Std.HashSet String := {}
  for n in (← IO.FS.readFile "prior.names").splitOn "\n" do
    prior := prior.insert n
  let mut todo := (← IO.FS.readFile "height.roots").splitOn "\n" |>.map String.toName
  let mut picked : Std.HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if picked.contains n || prior.contains n.toString then continue
    let some c := pool[n]? | throwError "Missing {n}"
    if c.isAxiom || c.isUnsafe || c.isPartial || n == `sorryAx ||
        n.toString.startsWith "Mathlib" || n.toString.startsWith "Drk" then
      throwError "Forbidden {n}"
    if let .quotInfo _ := c then throwError "Quotient {n}"
    picked := picked.insert n c
    todo := c.getUsedConstantsAsSet.toList ++ todo
    if let .inductInfo i := c then todo := i.all ++ i.ctors ++ todo
  let names := picked.keys.toArray.qsort Name.lt
  let values ← names.mapM fun n => do
    let some c := picked[n]? | throwError "Missing {n}"
    pure c
  saveModuleData "height.export" `HeightEvidence {
    isModule := false, imports := #[], constNames := names, constants := values,
    extraConstNames := #[], entries := #[] }
  IO.FS.writeFile "height.names" (String.intercalate "\n" (names.toList.map Name.toString))
  IO.println s!"Collected {names.size} additional declarations"
