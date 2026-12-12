import Lean
import Concise.CommutatorSpread
import Concise.CommutatorSpreadDraft
set_option maxHeartbeats 0
open Lean Elab Command
namespace CommutatorIntegrationAudit
def direct (env : Environment) (name : Name) : Array Name :=
  match env.checked.get.find? name with
  | some (.axiomInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.ctorInfo v) => v.type.getUsedConstants
  | some (.recInfo v) => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | _ => #[]
def reachable (env : Environment) (root : Name) : NameHashSet := Id.run do
  let mut seen : NameHashSet := {}
  let mut pending := #[root]
  let mut cursor := 0
  while cursor < pending.size do
    let name := pending[cursor]!
    cursor := cursor + 1
    if seen.contains name then continue
    seen := seen.insert name
    pending := pending ++ direct env name
  return seen




def oldName (n : Name) : Name :=
  n.replacePrefix `Concise.CommutatorSpread `Concise.CommutatorSpreadDraft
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

def renameType (e : Expr) : Expr :=
  Expr.replace (fun x => match x with
    | .const n us => some (.const (oldName n) us)
    | _ => none) e

run_cmd do
  let env ← getEnv
  let pairs : Array (Name × Name) := #[(`Concise.CommutatorSpreadDraft.commutator, `Concise.CommutatorSpread.commutator),
(`Concise.CommutatorSpreadDraft.commutatorSpread, `Concise.CommutatorSpread.commutatorSpread),
(`Concise.CommutatorSpreadDraft.commutator_square_trace, `Concise.CommutatorSpread.commutator_square_trace),
(`Concise.CommutatorSpreadDraft.commutator_spread, `Concise.CommutatorSpread.commutator_spread),
(`Concise.CommutatorSpreadDraft.commutator_spread_formula, `Concise.CommutatorSpread.commutator_spread_formula),
(`Concise.CommutatorSpreadDraft.commutator_of_same_rays, `Concise.CommutatorSpread.commutator_of_same_rays),
(`Concise.CommutatorSpreadDraft.commutatorSpread_of_same_rays, `Concise.CommutatorSpread.commutatorSpread_of_same_rays),
(`Concise.CommutatorSpreadDraft.commutator_form_scale, `Concise.CommutatorSpread.commutator_form_scale),
(`Concise.CommutatorSpreadDraft.commutatorSpread_form_scale, `Concise.CommutatorSpread.commutatorSpread_form_scale),
(`Concise.CommutatorSpreadDraft.matrixCommutator, `Concise.CommutatorSpread.matrixCommutator),
(`Concise.CommutatorSpreadDraft.matrixSpread, `Concise.CommutatorSpread.matrixSpread),
(`Concise.CommutatorSpreadDraft.matrixCommutator_toLin, `Concise.CommutatorSpread.matrixCommutator_toLin),
(`Concise.CommutatorSpreadDraft.signed_pairModulus, `Concise.CommutatorSpread.signed_pairModulus),
(`Concise.CommutatorSpreadDraft.matrix_commutator_square_trace, `Concise.CommutatorSpread.matrix_commutator_square_trace),
(`Concise.CommutatorSpreadDraft.matrix_spread, `Concise.CommutatorSpread.matrix_spread),
(`Concise.CommutatorSpreadDraft.compact_spread, `Concise.CommutatorSpread.compact_spread),
(`Concise.CommutatorSpreadDraft.noncompact_interior_spread, `Concise.CommutatorSpread.noncompact_interior_spread)]
  let mut rows : Array Json := #[]
  for (oldName, newName) in pairs do
    let some old := env.checked.get.find? oldName | throwError "Missing staged {oldName}"
    let some current := env.checked.get.find? newName | throwError "Missing canonical {newName}"
    unless current.levelParams == old.levelParams do throwError "Universe change {newName}"
    unless renameType current.type == old.type do throwError "Raw signature change {newName}"
    rows := rows.push (Json.mkObj [("staged",toJson oldName.toString),("canonical",toJson newName.toString),
      ("raw_type_and_universe_parameters_exact",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2CommutatorIntegration/signature-comparison.json" (Json.arr rows).pretty
  logInfo m!"Compared {rows.size} exact public signatures"

run_cmd do
  let env ← getEnv
  let checks : Array (Name × Array Name × Array Name) := #[(`Concise.CommutatorSpread.commutator_square_trace, #[`Concise.GenericTraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_trace, `Concise.GenericTraceProjectors.projector, `Concise.GenericTraceProjectors.functional, `Concise.ArbitraryHermitianGeometry.pairModulus], #[`Concise.TraceProjectors.triangle_projector_trace, `Concise.SolutionMembership.ProofMember]),
(`Concise.CommutatorSpread.commutator_spread_formula, #[`Concise.CommutatorSpread.commutator_square_trace, `Concise.CommutatorSpread.commutator_spread, `Concise.GenericTraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_trace], #[`Concise.TraceProjectors.triangle_projector_trace, `Concise.SolutionMembership.ProofMember]),
(`Concise.CommutatorSpread.commutatorSpread_of_same_rays, #[`Concise.CommutatorSpread.commutator_of_same_rays, `Concise.GenericTraceProjectors.projector_of_same_ray, `Concise.GenericTraceProjectors.projector_scale], #[`Concise.TraceProjectors.triangle_projector_trace, `Concise.SolutionMembership.ProofMember]),
(`Concise.CommutatorSpread.commutatorSpread_form_scale, #[`Concise.CommutatorSpread.commutator_form_scale, `Concise.GenericTraceProjectors.projector_form_scale], #[`Concise.TraceProjectors.triangle_projector_trace, `Concise.SolutionMembership.ProofMember]),
(`Concise.CommutatorSpread.matrix_commutator_square_trace, #[`Concise.CommutatorSpread.matrixCommutator_toLin, `Concise.GenericTraceProjectors.signed_matrix_projector, `Matrix.trace_toLin'_eq, `Concise.CommutatorSpread.commutator_square_trace, `Concise.GenericTraceProjectors.rankOne_mul], #[`Concise.TraceProjectors.triangle_projector_trace, `Concise.SolutionMembership.ProofMember]),
(`Concise.CommutatorSpread.compact_spread, #[`Concise.CommutatorSpread.matrix_spread, `Concise.CommutatorSpread.matrix_commutator_square_trace], #[`Concise.TraceProjectors.triangle_projector_trace, `Concise.SolutionMembership.ProofMember]),
(`Concise.CommutatorSpread.noncompact_interior_spread, #[`Concise.CommutatorSpread.matrix_spread, `Concise.HyperbolicPositiveCone.positive_diagonal_ne_zero, `Concise.HyperbolicPositiveCone.positive_affineLift_iff, `Concise.CommutatorSpread.commutator_square_trace], #[`Concise.TraceProjectors.triangle_projector_trace, `Concise.SolutionMembership.ProofMember])]
  let mut rows : Array Json := #[]
  for (root, required, forbidden) in checks do
    unless (env.checked.get.find? root).isSome do throwError "Missing root {root}"
    let reached := reachable env root
    for n in required do
      unless reached.contains n do throwError "Missing {root} -> {n}"
    for n in forbidden do
      if reached.contains n then throwError "Forbidden {root} -> {n}"
    rows := rows.push (Json.mkObj [("root",toJson root.toString),
      ("required",toJson (required.map Name.toString)),
      ("forbidden",toJson (forbidden.map Name.toString)),
      ("closure_count",toJson reached.size)])
  IO.FS.writeFile "/private/tmp/CH2CommutatorIntegration/routes.json" (Json.arr rows).pretty
  logInfo m!"Verified {rows.size} actual dependency routes"

run_cmd do
  let env ← getEnv
  let mut rows : Array Json := #[]
  let mut preserved : Array Json := #[]
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx]!
    unless owner == `Concise.CommutatorSpread do continue
    let axioms ← collectAxioms n
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "Unexpected axiom {n}: {a}"
    let previous := oldName n
    let some old := env.checked.get.find? previous | throwError "Missing old owned declaration {previous}"
    unless normalized info.type == normalized old.type do throwError "Changed owned signature {n}"
    unless (declValue info).map normalized == (declValue old).map normalized do
      throwError "Changed compiled body {n}"
    let oldAxioms ← collectAxioms previous
    unless axioms.size == oldAxioms.size && axioms.all (fun a => oldAxioms.contains a) do
      throwError "Changed axiom set {n}"
    preserved := preserved.push (Json.mkObj [("canonical",toJson n.toString),("staged",toJson previous.toString),
      ("type_and_body_exact_modulo_namespace_and_metadata",toJson true),("axioms_unchanged",toJson true)])
    rows := rows.push (Json.mkObj [("name",toJson n.toString),("module",toJson owner.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axioms.map Name.toString))])
  unless rows.size == 30 do throwError "Unexpected owned count {rows.size}"
  IO.FS.writeFile "/private/tmp/CH2CommutatorIntegration/owned-axioms.json" (Json.arr rows).pretty
  IO.FS.writeFile "/private/tmp/CH2CommutatorIntegration/compiled-preservation.json" (Json.arr preserved).pretty
  logInfo m!"Audited and compared {rows.size} owned declarations"
end CommutatorIntegrationAudit
#check Concise.CommutatorSpread.commutator
#print axioms Concise.CommutatorSpread.commutator
#check Concise.CommutatorSpread.commutatorSpread
#print axioms Concise.CommutatorSpread.commutatorSpread
#check Concise.CommutatorSpread.commutator_square_trace
#print axioms Concise.CommutatorSpread.commutator_square_trace
#check Concise.CommutatorSpread.commutator_spread
#print axioms Concise.CommutatorSpread.commutator_spread
#check Concise.CommutatorSpread.commutator_spread_formula
#print axioms Concise.CommutatorSpread.commutator_spread_formula
#check Concise.CommutatorSpread.commutator_of_same_rays
#print axioms Concise.CommutatorSpread.commutator_of_same_rays
#check Concise.CommutatorSpread.commutatorSpread_of_same_rays
#print axioms Concise.CommutatorSpread.commutatorSpread_of_same_rays
#check Concise.CommutatorSpread.commutator_form_scale
#print axioms Concise.CommutatorSpread.commutator_form_scale
#check Concise.CommutatorSpread.commutatorSpread_form_scale
#print axioms Concise.CommutatorSpread.commutatorSpread_form_scale
#check Concise.CommutatorSpread.matrixCommutator
#print axioms Concise.CommutatorSpread.matrixCommutator
#check Concise.CommutatorSpread.matrixSpread
#print axioms Concise.CommutatorSpread.matrixSpread
#check Concise.CommutatorSpread.matrixCommutator_toLin
#print axioms Concise.CommutatorSpread.matrixCommutator_toLin
#check Concise.CommutatorSpread.signed_pairModulus
#print axioms Concise.CommutatorSpread.signed_pairModulus
#check Concise.CommutatorSpread.matrix_commutator_square_trace
#print axioms Concise.CommutatorSpread.matrix_commutator_square_trace
#check Concise.CommutatorSpread.matrix_spread
#print axioms Concise.CommutatorSpread.matrix_spread
#check Concise.CommutatorSpread.compact_spread
#print axioms Concise.CommutatorSpread.compact_spread
#check Concise.CommutatorSpread.noncompact_interior_spread
#print axioms Concise.CommutatorSpread.noncompact_interior_spread
