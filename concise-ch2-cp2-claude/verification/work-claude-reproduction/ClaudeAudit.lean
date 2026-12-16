import ClaudeBridge
import Lean

/-! Audit every declaration owned by the model modules: its axioms, and whether the constants
reachable from its type and value include numbers, lists or Booleans. Output is JSON lines. -/
open Lean Elab Command

def modelModules : List Name := [`ClaudeReproduce, `ClaudeRing, `ClaudeDesign, `ClaudeTable, `ClaudeBridge]

partial def reach (env : Environment) (n : Name) (seen : NameSet) : NameSet :=
  if seen.contains n then seen else
  let seen := seen.insert n
  match env.find? n with
  | none => seen
  | some ci =>
    let s := ci.type.getUsedConstants.foldl (fun s c => reach env c s) seen
    match ci.value? (allowOpaque := true) with
    | some v => v.getUsedConstants.foldl (fun s c => reach env c s) s
    | none =>
      match ci with
      | .inductInfo i => i.ctors.foldl (fun s c => reach env c s) s
      | _ => s

def flagged : List Name := [`Nat, `Int, `Bool, `List, `Array, `String, `Classical.choice,
  `propext, `Quot.sound, `sorryAx, `Decidable]

elab "#model_audit" : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut rows : Array String := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := mods[idx.toNat]!
    unless modelModules.contains m do continue
    let ax ← liftCoreM (collectAxioms n)
    let r := reach env n {}
    let hits := flagged.filter r.contains
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
    rows := rows.push (s!"\{\"name\":\"{n}\",\"module\":\"{m}\",\"kind\":\"{kind}\"," ++
      s!"\"axioms\":{(ax.map (fun a => s!"\"{a}\"")).toList},\"reaches\":{hits.map (fun a => s!"\"{a}\"")}}")
  for r in rows.qsort (· < ·) do
    IO.println r

#model_audit
