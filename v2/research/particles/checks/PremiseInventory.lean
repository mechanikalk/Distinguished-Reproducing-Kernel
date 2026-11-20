import Particles
import Lean

/-! Export compiled local declaration types, binders and actual references.
This is an inventory of quantified conditions, not a claim that they are
undischarged assumptions of the constructed modes. Definitional domain choices
and application/source correspondence are reviewed separately in docs. -/
set_option pp.proofs.withType true
set_option maxHeartbeats 0 in
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let isLocal (n : Name) : Bool :=
    (`Particles).isPrefixOf n || (`Drk).isPrefixOf n || (`HilbertPolya).isPrefixOf n
  let localRefs (e : Expr) : Array String :=
    (e.getUsedConstants.filterMap fun n => do
      let idx ← env.getModuleIdxFor? n
      if isLocal env.header.moduleNames[idx.toNat]! then some n.toString else none).qsort (· < ·)
  let mut rows : Array Json := #[]
  let mut propCount := 0
  let mut instanceCount := 0
  let mut declarationsWithProps := 0
  let constants := env.constants.toList.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  for (name, info) in constants do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless isLocal mod do continue
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | .quotInfo _ => "quotient"
    let (typeText, parameters, propN, instanceN) ← liftTermElabM do
      let typeText := (← ppExpr info.type).pretty
      forallTelescope info.type fun args _ => do
        let mut parameters : Array Json := #[]
        let mut propN := 0
        let mut instanceN := 0
        for i in [:args.size] do
          let decl ← args[i]!.fvarId!.getDecl
          let proposition ← isProp decl.type
          let instanceBinder := decl.binderInfo == BinderInfo.instImplicit
          if proposition then propN := propN + 1
          if instanceBinder then instanceN := instanceN + 1
          parameters := parameters.push (Json.mkObj [
            ("position", toJson i), ("name", toJson decl.userName.toString),
            ("type", toJson (← ppExpr decl.type).pretty),
            ("is_proposition", toJson proposition),
            ("is_instance", toJson instanceBinder),
            ("explicit", toJson (decl.binderInfo == BinderInfo.default))])
        pure (typeText, parameters, propN, instanceN)
    propCount := propCount + propN
    instanceCount := instanceCount + instanceN
    if propN > 0 then declarationsWithProps := declarationsWithProps + 1
    let bodyRefs := match info.value? (allowOpaque := true) with
      | some v => localRefs v
      | none => #[]
    rows := rows.push (Json.mkObj [
      ("name", toJson name.toString), ("module", toJson mod.toString),
      ("kind", toJson kind), ("type", toJson typeText),
      ("parameters", toJson parameters),
      ("type_references", toJson (localRefs info.type)),
      ("body_references", toJson bodyRefs)])
  let result := Json.mkObj [
    ("scope", toJson "All compiled declarations from local Particles, Drk and HilbertPolya modules, including generated/private declarations; external library declarations excluded."),
    ("format", toJson "Types use Lean's pretty printer; omitted proof terms carry their types. References are extracted from the underlying expressions. Proposition and instance flags can overlap; neither count is a count of independent model assumptions."),
    ("interpretation", toJson "Proposition binders are quantified conditions, not automatically undischarged model premises. Actual type/body references differ from module imports. See the curated premise ledger for call-site discharge and definitional choices."),
    ("declaration_count", toJson rows.size),
    ("declarations_with_proposition_binders", toJson declarationsWithProps),
    ("proposition_binder_count", toJson propCount),
    ("instance_binder_count", toJson instanceCount),
    ("declarations", toJson rows)]
  IO.FS.writeFile "verification/premises.json" result.pretty
  logInfo m!"PARTICLE_PREMISES declarations={rows.size} withPropositions={declarationsWithProps} propositionBinders={propCount} instanceBinders={instanceCount}"
