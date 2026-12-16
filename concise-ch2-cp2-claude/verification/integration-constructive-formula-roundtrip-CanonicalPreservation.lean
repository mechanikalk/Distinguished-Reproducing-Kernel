import Lean
import Concise.ConstructiveFormulaRoundtrip
import FormulaRoundtripDraft
set_option maxHeartbeats 0
open Lean Elab Command

def oldName (n : Name) : Name :=
  (n.toString.replace "_private.Concise.ConstructiveFormulaRoundtrip." "_private.FormulaRoundtripDraft."
    |>.replace "Concise.ConstructiveRoundtrip." "Concise.ConstructiveRoundtripDraft.").toName

partial def normalized : Expr → Expr
  | .const n ls => .const (oldName n) ls
  | .mdata _ body => normalized body
  | .app fn arg => .app (normalized fn) (normalized arg)
  | .lam n type body bi => .lam n (normalized type) (normalized body) bi
  | .forallE n type body bi => .forallE n (normalized type) (normalized body) bi
  | .letE n type value body nondep => .letE n (normalized type) (normalized value) (normalized body) nondep
  | .proj type idx body => .proj (oldName type) idx (normalized body)
  | e => e

def declValue : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

def declKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo _ => "inductive"

run_cmd do
  let env ← getEnv
  let mut rows : Array Json := #[]
  let mut previousNames : Array Name := #[]
  for (n,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless env.header.moduleNames[idx]! == `Concise.ConstructiveFormulaRoundtrip do continue
    let previous := oldName n
    let some old := env.checked.get.find? previous | throwError "Missing frozen declaration {previous}"
    unless normalized info.type == normalized old.type do throwError "Signature changed: {n}"
    unless info.levelParams == old.levelParams do throwError "Universe parameters changed: {n}"
    unless declKind info == declKind old do throwError "Declaration kind changed: {n}"
    let valueEqual := (declValue info).map normalized == (declValue old).map normalized
    unless valueEqual do throwError "Body changed after namespace rewrite: {n}"
    let newAxioms := (← collectAxioms n).qsort Name.lt
    let oldAxioms := (← collectAxioms previous).qsort Name.lt
    unless newAxioms == oldAxioms do throwError "Axiom sets changed: {n}"
    previousNames := previousNames.push previous
    rows := rows.push (Json.mkObj [("canonical",toJson n.toString),("staged",toJson previous.toString),
      ("signature_exact",toJson true),("body_exact",toJson true),("universes_exact",toJson true),
      ("kind",toJson (declKind info)),("axioms_exact",toJson true),("axioms",toJson (newAxioms.map Name.toString))])
  let mut oldCount := 0
  for (n,_) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless #[`PairingRoundtripDraft, `FormulaRoundtripDraft].contains env.header.moduleNames[idx]! do continue
    oldCount := oldCount + 1
    unless previousNames.contains n do throwError "Frozen declaration missing from canonical module: {n}"
  unless rows.size == 58 && oldCount == 58 do throwError "Unexpected correspondence counts {rows.size}/{oldCount}"
  IO.FS.writeFile "/private/tmp/CH2FormulaRoundtrip/compiled-preservation.json" (Json.arr rows).pretty
  logInfo m!"All {rows.size} owned declaration types, bodies, universes and kinds exactly preserved after namespace renaming"
