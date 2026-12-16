import Lean
open Lean
partial def walk (n : Name) (seen : IO.Ref (Std.HashSet Name)) (path : List Name) : IO Unit := do
  if ["Lean","Init","Std"].contains n.getRoot.toString then return
  if (← seen.get).contains n then return
  if path.contains n then throw <| IO.userError s!"cycle at {n} <- {path.take 16}"
  let p ← findOLean n
  let (d,_) ← readModuleData p
  for i in d.imports do
    walk i.module seen (n::path)
  seen.modify (·.insert n)
  IO.println s!"{n} {path.length}"
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let seen ← IO.mkRef (∅ : Std.HashSet Name)
  for root in args do walk root.toName seen []
