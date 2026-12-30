import Lean.Replay
import Lean.Elab.Command
import Lean.Util.FoldConsts

/- Produce bare kernel data only. No imports, environment extensions, executable
   commands or theorems from subsequent chapters are serialized here. -/
open Lean Elab Command in
run_cmd do
  let names := (← IO.FS.readFile "wanted").splitOn "\n"
  let mut want : Std.HashSet String := {}
  for n in names do want := want.insert n
  let (archive, _) ← readModuleData "original"
  unless archive.imports.isEmpty && archive.entries.isEmpty &&
      archive.extraConstNames.isEmpty && !archive.isModule &&
      archive.constants.size == 14313 do throwError "Unexpected predecessor"
  let mut kept : Std.HashMap Name ConstantInfo := {}
  for c in archive.constants do
    let n := c.name
    if !want.contains n.toString then continue
    if c.isAxiom || c.isUnsafe || c.isPartial then throwError s!"Forbidden {n}"
    if let .quotInfo _ := c then throwError "Quotient"
    kept := kept.insert n c
  unless kept.size == names.length && want.size == names.length do throwError "Name mismatch"
  for (n,c) in kept.toList do
    for d in c.getUsedConstantsAsSet.toList do
      unless kept.contains d do throwError s!"Missing dependency {n} -> {d}"
  let keys := kept.keys.toArray.qsort Name.lt
  let out : ModuleData := {
    isModule := false, imports := #[], constNames := keys,
    constants := keys.map (fun n => kept[n]!), extraConstNames := #[], entries := #[] }
  saveModuleData "reduced" `ModularPredecessor out
  IO.println s!"Retained {kept.size} declarations from {archive.constants.size}"
