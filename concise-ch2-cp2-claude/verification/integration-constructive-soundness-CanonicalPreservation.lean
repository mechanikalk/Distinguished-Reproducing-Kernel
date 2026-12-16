import Lean
import SoundnessReductionDraft
import Concise.ConstructiveSoundness
set_option maxHeartbeats 0
open Lean Elab Command
namespace CanonicalSoundnessPreservation

/-- Rename declaration namespaces and the module path embedded in hygienic
binder names; retain every name component outside that exact module name. -/
def renamed : Name → Name
  | .anonymous => .anonymous
  | .num p n => .num (renamed p) n
  | .str p s =>
    let p := renamed p
    if s == "SoundnessReductionDraft" then
      let p := match p with | .str _ "Concise" => p | _ => .str p "Concise"
      .str p "ConstructiveSoundness"
    else .str p s

def renameExpr : Expr → Expr
  | .const n us => .const (renamed n) us
  | .app f a => .app (renameExpr f) (renameExpr a)
  | .lam n t b i => .lam (renamed n) (renameExpr t) (renameExpr b) i
  | .forallE n t b i => .forallE (renamed n) (renameExpr t) (renameExpr b) i
  | .letE n t v b nd => .letE (renamed n) (renameExpr t) (renameExpr v) (renameExpr b) nd
  | .mdata d e => .mdata d (renameExpr e)
  | .proj n i e => .proj (renamed n) i (renameExpr e)
  | e => e

def body (i : ConstantInfo) : Option Expr :=
  match i with
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

run_cmd do
  let env ← getEnv
  let mut rows : Array Json := #[]
  let mut canonicalCount := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if env.header.moduleNames[idx]! == `Concise.ConstructiveSoundness then
      canonicalCount := canonicalCount + 1
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx]! == `SoundnessReductionDraft do continue
    let target := renamed name
    let some fresh := env.checked.get.find? target | throwError "Missing canonical {target}"
    let some targetIdx := env.getModuleIdxFor? target | throwError "Unowned target {target}"
    unless env.header.moduleNames[targetIdx]! == `Concise.ConstructiveSoundness do
      throwError "Wrong canonical owner {target}"
    unless reprStr (renameExpr info.type) == reprStr fresh.type do
      throwError "Raw type differs: {name}"
    unless reprStr ((body info).map renameExpr) == reprStr (body fresh) do
      throwError "Raw proof body differs: {name}"
    unless reprStr info.levelParams == reprStr fresh.levelParams do
      throwError "Raw universe parameters differ: {name}"
    let oldAxioms ← collectAxioms name
    let newAxioms ← collectAxioms target
    unless oldAxioms.isEmpty && newAxioms.isEmpty do
      throwError "Nonempty preserved axioms {name}: {oldAxioms}, {newAxioms}"
    rows := rows.push (Json.mkObj [("scratch",toJson name.toString),
      ("canonical",toJson target.toString),("raw_type_equal_after_module_rename",toJson true),
      ("raw_body_equal_after_module_rename",toJson true),("raw_universes_equal",toJson true),
      ("scratch_axioms",toJson (oldAxioms.map Name.toString)),
      ("canonical_axioms",toJson (newAxioms.map Name.toString))])
  unless rows.size == 19 && canonicalCount == 19 do
    throwError "Incomplete ownership census: {rows.size} vs {canonicalCount}"
  IO.FS.writeFile "/private/tmp/CH2SoundnessReduction/canonical-compiled-preservation.json" (Json.arr rows).pretty
  logInfo m!"All {rows.size} owned raw types/proof bodies/universes/empty axiom sets preserved"
end CanonicalSoundnessPreservation
