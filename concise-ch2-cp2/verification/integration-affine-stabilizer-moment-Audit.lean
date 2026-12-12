import Lean
import Concise.AffineStabilizerMoment
import AffineStabilizerMomentDraft
set_option maxHeartbeats 0
namespace ConciseAuditMemo

open Lean

structure Node where
  dependencies : Array Name
  isAxiom : Bool
  kind : String

def direct (env : Environment) (name : Name) : Node :=
  match env.checked.get.find? name with
  | some (.axiomInfo v) => ⟨v.type.getUsedConstants, true, "axiom"⟩
  | some (.defnInfo v) => ⟨v.type.getUsedConstants ++ v.value.getUsedConstants, false, "definition"⟩
  | some (.thmInfo v) => ⟨v.type.getUsedConstants ++ v.value.getUsedConstants, false, "theorem"⟩
  | some (.opaqueInfo v) => ⟨v.type.getUsedConstants ++ v.value.getUsedConstants, false, "opaque"⟩
  | some (.quotInfo _) => ⟨#[], false, "quotient"⟩
  | some (.ctorInfo v) => ⟨v.type.getUsedConstants, false, "constructor"⟩
  | some (.recInfo v) => ⟨v.type.getUsedConstants, false, "recursor"⟩
  | some (.inductInfo v) => ⟨v.type.getUsedConstants ++ v.ctors.toArray, false, "inductive"⟩
  | none => ⟨#[], false, "missing"⟩

structure Graph where
  nodes : NameMap Node := {}
  reverse : NameMap (Array Name) := {}
  names : Array Name := #[]
  axioms : Array Name := #[]
  edgeCount : Nat := 0

def buildGraph (env : Environment) (roots : Array Name) : Graph := Id.run do
  let mut graph : Graph := {}
  let mut pending := roots
  let mut cursor := 0
  while cursor < pending.size do
    let name := pending[cursor]!
    cursor := cursor + 1
    if graph.nodes.contains name then continue
    let node := direct env name
    graph := { graph with
      nodes := graph.nodes.insert name node
      names := graph.names.push name
      axioms := if node.isAxiom then graph.axioms.push name else graph.axioms
      edgeCount := graph.edgeCount + node.dependencies.size }
    for dependency in node.dependencies do
      let parents := (graph.reverse.find? dependency).getD #[]
      graph := { graph with reverse := graph.reverse.insert dependency (parents.push name) }
      pending := pending.push dependency
  return graph

def collectAll (graph : Graph) : NameMap (Array Name) := Id.run do
  let mut results : NameMap (Array Name) := {}
  for axiomName in graph.axioms do
    let mut visited : NameHashSet := {}
    let mut pending := #[axiomName]
    let mut cursor := 0
    while cursor < pending.size do
      let name := pending[cursor]!
      cursor := cursor + 1
      if visited.contains name then continue
      visited := visited.insert name
      let previous := (results.find? name).getD #[]
      results := results.insert name (previous.push axiomName)
      pending := pending ++ (graph.reverse.find? name).getD #[]
  return results

def sorted (results : NameMap (Array Name)) (name : Name) : Array Name :=
  ((results.find? name).getD #[]).qsort Name.lt


def pathTo (g : Graph) (root target : Name) : Array Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut queue : Array (Name × Array Name) := #[(root, #[root])]
  let mut cursor := 0
  while cursor < queue.size do
    let (n,path) := queue[cursor]!
    cursor := cursor + 1
    if n == target then return path
    if seen.contains n then continue
    seen := seen.insert n
    for dep in ((g.nodes.find? n).getD ⟨#[],false,"missing"⟩).dependencies do
      queue := queue.push (dep,path.push dep)
  return #[]
end ConciseAuditMemo
open Lean Elab Command ConciseAuditMemo in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (name,_) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if env.header.moduleNames[idx]! == `Concise.AffineStabilizerMoment then names := names.push name
  unless names.size > 0 do throwError "No owned declarations"
  let g := buildGraph env names
  let memo := collectAll g
  for n in #[`Concise.HamiltonianNormalization.source_normalized_lift_ratio, `Concise.HamiltonianNormalization.normalized_counterexample, `Concise.HamiltonianNormalization.printed_scalar_equality_false] do
    if g.nodes.contains n then throwError "Unexpected Hamiltonian-normalization/refutation dependency {n}"
  let mut rows : Array Json := #[]
  for name in names do
    let axs := (← collectAxioms name).qsort Name.lt
    unless axs == sorted memo name do throwError "Memo/builtin discrepancy {name}"
    for ax in axs do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {name}: {ax}"
    let some info := env.checked.get.find? name | throwError "Missing {name}"
    rows := rows.push (Json.mkObj [("name",toJson name.toString),("axioms",toJson (axs.map Name.toString)),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other"))])
  IO.FS.writeFile "/private/tmp/CH2AffineMomentIntegration/owned-axioms.json" (Json.arr rows).pretty
  let specs : Array (Name × Array Name) := #[(`Concise.AffineStabilizerMoment.extend_skew, #[`Concise.AffineStabilizerMoment.pairing_extend_left, `Concise.AffineStabilizerMoment.pairing_extend_right, `Concise.AffineStabilizerMoment.extend]), (`Concise.AffineStabilizerMoment.affineMoment_formula, #[`Concise.AffineStabilizerMoment.affineMoment_eq_moment, `Concise.AffineStabilizerMoment.pairing_extend_left, `Concise.ProjectorCovariance.moment_form_scale, `Concise.ProjectorCovariance.rayMoment, `Concise.HermitianCycles.affine_pairing]), (`Concise.AffineStabilizerMoment.affineMoment_trace, #[`Concise.ProjectorCovariance.moment_trace, `LinearMap.trace, `Concise.AffineStabilizerMoment.extend]), (`Concise.AffineStabilizerMoment.affine_stabilizer_moment_readout, #[`Concise.AffineStabilizerMoment.affineRay_nonnull, `Concise.AffineStabilizerMoment.extend_local_skew, `Concise.AffineStabilizerMoment.affineMoment_real, `Concise.AffineStabilizerMoment.affineMoment_formula, `Concise.AffineStabilizerMoment.centralFrame_skew, `Concise.AffineStabilizerMoment.centralFrame_readout]), (`Concise.AffineStabilizerMoment.centralFrame_readout, #[`Concise.AffineStabilizerMoment.centralFrame, `Concise.AffineStabilizerMoment.tailPair_self, `inner_self_eq_norm_sq_to_K, `Concise.HamiltonianNormalization.sign_sq]), (`Concise.AffineStabilizerMoment.affineMoment_later_convention, #[`Concise.ProjectorCovariance.moment_form_scale, `Concise.ProjectorCovariance.rayMoment_mk, `Concise.AffineStabilizerMoment.localForm]), (`Concise.AffineStabilizerMoment.physical_stabilizer_moment_readout, #[`Concise.AffineStabilizerMoment.physical_nonnull, `Concise.AffineStabilizerMoment.affineRay_nonnull, `Concise.AffineStabilizerMoment.extend_local_skew, `Concise.AffineStabilizerMoment.affineMoment_formula, `Concise.AffineStabilizerMoment.centralFrame_readout_real]), (`Concise.AffineStabilizerMoment.affineMoment_real, #[`Concise.ProjectorCovariance.rayMoment_real, `Concise.AffineStabilizerMoment.localForm_hermitian, `Concise.AffineStabilizerMoment.extend_local_skew]), (`Concise.AffineStabilizerMoment.noncompact_physical_iff, #[`Concise.AffineStabilizerMoment.Physical, `Concise.AffineStabilizerMoment.energy, `Concise.AffineStabilizerMoment.feature])]
  let mut paths : Array Json := #[]
  for (root,required) in specs do
    let graph := buildGraph env #[root]
    for n in required do unless graph.nodes.contains n do throwError "Missing required route {root} → {n}"
    paths := paths.push (Json.mkObj [("root",toJson root.toString),("required",toJson (required.map Name.toString)),
      ("axioms",toJson ((sorted memo root).map Name.toString)),("nodes",toJson graph.nodes.size),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2AffineMomentIntegration/routes.json" (Json.arr paths).pretty
  IO.FS.writeFile "/private/tmp/CH2AffineMomentIntegration/graph-summary.json"
    (Json.mkObj [("nodes",toJson g.nodes.size),("edges",toJson g.edgeCount),("owned",toJson names.size),
      ("all_owned_builtin_memo_equal",toJson true)]).pretty
  logInfo m!"All {rows.size} owned declarations standard-axiom-only; builtin/memo exact; {paths.size} affine moment construction routes passed"
set_option pp.universes true
#check @Concise.AffineStabilizerMoment.tailPair
#check @Concise.AffineStabilizerMoment.feature
#check @Concise.AffineStabilizerMoment.energy
#check @Concise.AffineStabilizerMoment.tailPair_eq_inner
#check @Concise.AffineStabilizerMoment.tailPair_self
#check @Concise.AffineStabilizerMoment.tail
#check @Concise.AffineStabilizerMoment.includeTail
#check @Concise.AffineStabilizerMoment.extend
#check @Concise.AffineStabilizerMoment.tail_affineLift
#check @Concise.AffineStabilizerMoment.extend_affine
#check @Concise.AffineStabilizerMoment.extend_base
#check @Concise.AffineStabilizerMoment.FrameSkewAdjoint
#check @Concise.AffineStabilizerMoment.pairing_extend_left
#check @Concise.AffineStabilizerMoment.pairing_extend_right
#check @Concise.AffineStabilizerMoment.extend_skew
#check @Concise.AffineStabilizerMoment.localForm
#check @Concise.AffineStabilizerMoment.sign_ne_zero
#check @Concise.AffineStabilizerMoment.localForm_apply
#check @Concise.AffineStabilizerMoment.localForm_hermitian
#check @Concise.AffineStabilizerMoment.extend_local_skew
#check @Concise.AffineStabilizerMoment.affineLift_nonzero
#check @Concise.AffineStabilizerMoment.affineRay
#check @Concise.AffineStabilizerMoment.affineMoment
#check @Concise.AffineStabilizerMoment.affineMoment_eq_moment
#check @Concise.AffineStabilizerMoment.affineMoment_trace
#check @Concise.AffineStabilizerMoment.affineMoment_formula
#check @Concise.AffineStabilizerMoment.affineRay_nonnull
#check @Concise.AffineStabilizerMoment.affineMoment_real
#check @Concise.AffineStabilizerMoment.centralFrame
#check @Concise.AffineStabilizerMoment.centralFrame_apply
#check @Concise.AffineStabilizerMoment.centralFrame_skew
#check @Concise.AffineStabilizerMoment.signedDenominator_energy
#check @Concise.AffineStabilizerMoment.centralFrame_readout
#check @Concise.AffineStabilizerMoment.affine_stabilizer_moment_readout
#check @Concise.AffineStabilizerMoment.affineMoment_later_convention
#check @Concise.AffineStabilizerMoment.realSign
#check @Concise.AffineStabilizerMoment.sign_ofReal
#check @Concise.AffineStabilizerMoment.signedDenominator_eq_real
#check @Concise.AffineStabilizerMoment.Physical
#check @Concise.AffineStabilizerMoment.physical_nonnull
#check @Concise.AffineStabilizerMoment.compact_physical
#check @Concise.AffineStabilizerMoment.noncompact_physical_iff
#check @Concise.AffineStabilizerMoment.centralFrame_readout_real
#check @Concise.AffineStabilizerMoment.physical_stabilizer_moment_readout
namespace AffineMomentPreservation
open Lean Elab Command
def renamed (n : Name) : Name :=
  let n := n.replacePrefix `Concise.AffineStabilizerMomentDraft `Concise.AffineStabilizerMoment
  n.replacePrefix `_private.AffineStabilizerMomentDraft `_private.Concise.AffineStabilizerMoment

def renameExpr (e : Expr) : Expr :=
  Expr.replace (fun x => match x with
    | .const n us => some (.const (renamed n) us)
    | .lam n ty body bi => if renamed n == n then none else some (.lam (renamed n) ty body bi)
    | .forallE n ty body bi => if renamed n == n then none else some (.forallE (renamed n) ty body bi)
    | .letE n ty val body nondep => if renamed n == n then none else some (.letE (renamed n) ty val body nondep)
    | _ => none) e

def body (i : ConstantInfo) : Option Expr :=
  match i with
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

run_cmd do
  let env ← getEnv
  let mut rows : Array Json := #[]
  let mut targetCount := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if env.header.moduleNames[idx]! == `Concise.AffineStabilizerMoment then
      targetCount := targetCount + 1
  for (name, oldInfo) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx]! == `AffineStabilizerMomentDraft do continue
    let canonical := renamed name
    let some newInfo := env.checked.get.find? canonical | throwError "Missing canonical {canonical}"
    let some newIdx := env.getModuleIdxFor? canonical | throwError "Missing owner {canonical}"
    unless env.header.moduleNames[newIdx]! == `Concise.AffineStabilizerMoment do
      throwError "Wrong canonical owner {canonical}"
    unless oldInfo.levelParams == newInfo.levelParams do throwError "Changed levels {name}"
    unless renameExpr oldInfo.type == newInfo.type do throwError "Changed raw type {name}"
    unless (body oldInfo).map renameExpr == body newInfo do throwError "Changed raw body {name}"
    let axs ← collectAxioms canonical
    let oldaxs ← collectAxioms name
    unless axs.qsort Name.lt == oldaxs.qsort Name.lt do throwError "Changed axiom set {name}"
    rows := rows.push (Json.mkObj [("old",toJson name.toString),("canonical",toJson canonical.toString),
      ("raw_type_equal_after_rename",toJson true),("raw_body_equal_after_rename",toJson true),
      ("level_parameters_equal",toJson true),("axioms_equal",toJson true)])
  unless rows.size == targetCount && targetCount == 65 do
    throwError "Owned census differs: {rows.size} versus {targetCount}"
  IO.FS.writeFile "/private/tmp/CH2AffineMomentIntegration/compiled-preservation.json" (Json.arr rows).pretty
  logInfo m!"Preserved every type/body/universe/axiom set of {rows.size} owned declarations"
end AffineMomentPreservation
