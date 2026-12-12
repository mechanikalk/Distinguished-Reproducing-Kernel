import Concise
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace CanonicalPairingAudit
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



def modules : Array Name := #[(Name.str (Name.str Name.anonymous "Concise") "PairingRecovery"),(Name.str (Name.str Name.anonymous "Concise") "PairingMember"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairingMember"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidityBase"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity")]
def changes : Array Name := #[(Name.str (Name.str (Name.str Name.anonymous "Concise") "ProjectiveArithmetic") "arithmetic_valid"),(Name.str (Name.str (Name.str Name.anonymous "Concise") "CarriedArithmetic") "state_add_model"),(Name.str (Name.str (Name.str Name.anonymous "Concise") "CarriedArithmetic") "state_mul_model"),(Name.str (Name.str (Name.str Name.anonymous "Concise") "CarriedArithmetic") "state_neg_model"),(Name.str (Name.str (Name.str Name.anonymous "Concise") "CarriedArithmetic") "state_sub_model"),(Name.str (Name.str (Name.str Name.anonymous "Concise") "CarriedArithmetic") "state_arithmetic_valid")]
def expected : Array (Name × Name × String) := #[
((Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing") "affine_diagonal_expand"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing") "anchor"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing"),"definition"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing") "form_eq_of_ball_diagonal"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing") "noncompact_kernel_pairing_exists_unique"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing") "noncompact_kernel_pairing_unique"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing") "noncompact_kernel_projection_exists_unique"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing") "noncompact_kernel_quadrance_spread"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing") "opposite_scales_in_ball"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing") "tail"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing"),"definition"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairingMember") "TableCompatible"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairingMember"),"definition"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairingMember") "pairing_exists_unique_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairingMember") "pairing_of_member"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairingMember") "pairing_unique_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PairingMember") "TableCompatible"),(Name.str (Name.str Name.anonymous "Concise") "PairingMember"),"definition"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PairingMember") "pairing_exists_unique_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "PairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PairingMember") "pairing_member_history"),(Name.str (Name.str Name.anonymous "Concise") "PairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PairingMember") "pairing_of_member"),(Name.str (Name.str Name.anonymous "Concise") "PairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PairingMember") "pairing_unique_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "PairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PairingRecovery") "compact_kernel_pairing_exists_unique"),(Name.str (Name.str Name.anonymous "Concise") "PairingRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PairingRecovery") "compact_kernel_pairing_unique"),(Name.str (Name.str Name.anonymous "Concise") "PairingRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PairingRecovery") "compact_kernel_projection_exists_unique"),(Name.str (Name.str Name.anonymous "Concise") "PairingRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PairingRecovery") "compact_kernel_quadrance_spread"),(Name.str (Name.str Name.anonymous "Concise") "PairingRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PairingRecovery") "form_eq_of_affine_diagonal"),(Name.str (Name.str Name.anonymous "Concise") "PairingRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PairingRecovery") "form_eq_of_diagonal"),(Name.str (Name.str Name.anonymous "Concise") "PairingRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PairingRecovery") "form_eq_of_diagonal_cubes"),(Name.str (Name.str Name.anonymous "Concise") "PairingRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PairingRecovery") "real_cube_injective"),(Name.str (Name.str Name.anonymous "Concise") "PairingRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PairingRecovery") "signed_form_unique"),(Name.str (Name.str Name.anonymous "Concise") "PairingRecovery"),"theorem"),
((Name.str (Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing") "anchor") "eq_1"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing"),"theorem"),
((Name.str (Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing") "opposite_scales_in_ball") "_simp_1_1"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing"),"theorem"),
((Name.str (Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing") "tail") "_proof_1"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing"),"theorem"),
((Name.str (Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing") "tail") "eq_1"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairing"),"theorem"),
((Name.str (Name.str (Name.str (Name.str Name.anonymous "Concise") "NoncompactPairingMember") "TableCompatible") "_proof_1"),(Name.str (Name.str Name.anonymous "Concise") "NoncompactPairingMember"),"theorem"),
((Name.str (Name.str (Name.str (Name.str Name.anonymous "Concise") "PairingMember") "TableCompatible") "_proof_1"),(Name.str (Name.str Name.anonymous "Concise") "PairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "BallKernelCompatible"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"definition"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "form_eq_of_anchor_ball_cubes"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "kernel_anchor_cube"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "kernel_anchor_nonzero"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "kernel_compatible_of_phase"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "kernel_diagonal_cubes"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "kernel_form_ratio"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "kernel_normalized_hermitian"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "kernel_pairing_classification"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "kernel_pairing_normalized"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "kernel_pairing_phase"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "kernel_projection_exists_unique"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "kernel_projector"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "kernel_quadrance_spread"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "kernel_zero_iff"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "projector_scalar"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "signed_anchor"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"theorem"),
((Name.str (Name.str (Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery") "kernel_zero_iff") "_simp_1_1"),(Name.str (Name.str Name.anonymous "Concise") "PhaseRecovery"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "TableCompatible"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"definition"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "compatible_iff_kernel_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "compatible_iff_kernel_of_member"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "normalized_exists_unique_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "normalized_exists_unique_of_member"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "normalized_hermitian_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "normalized_hermitian_of_member"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "normalized_pairing_of_member"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "pairing_classification_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "pairing_normalized_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "pairing_of_member"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "projection_exists_unique_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "projection_exists_unique_of_member"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "projector_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "projector_of_member"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "quadrance_spread_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "quadrance_spread_of_member"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"theorem"),
((Name.str (Name.str (Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember") "TableCompatible") "_proof_1"),(Name.str (Name.str Name.anonymous "Concise") "PhasePairingMember"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity") "subtraction_of_formula"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidityBase"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity") "multiplication_of_formula"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidityBase"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity") "division_of_formula"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity") "valid_iff_nonzero"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidityBase"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity") "multiplication_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidityBase"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity") "subtraction_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidityBase"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity") "valid_of_nonzero"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidityBase"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity") "negation_of_formula"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidityBase"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity") "reciprocal_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity") "addition_of_formula"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidityBase"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity") "addition_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidityBase"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity") "negation_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidityBase"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity") "reciprocal_of_formula"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity") "division_valid_iff_of_formula"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity"),"theorem"),
((Name.str (Name.str (Name.str (Name.num (Name.str (Name.str (Name.str Name.anonymous "_private") "Concise") "IncidenceValidityBase") 0) "Concise") "IncidenceValidity") "cross_nonzero_inputs"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidityBase"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity") "division_of_accepted"),(Name.str (Name.str Name.anonymous "Concise") "IncidenceValidity"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "ProjectiveArithmetic") "arithmetic_valid"),(Name.str (Name.str Name.anonymous "Concise") "ProjectiveArithmetic"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "CarriedArithmetic") "state_add_model"),(Name.str (Name.str Name.anonymous "Concise") "CarriedArithmetic"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "CarriedArithmetic") "state_mul_model"),(Name.str (Name.str Name.anonymous "Concise") "CarriedArithmetic"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "CarriedArithmetic") "state_neg_model"),(Name.str (Name.str Name.anonymous "Concise") "CarriedArithmetic"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "CarriedArithmetic") "state_sub_model"),(Name.str (Name.str Name.anonymous "Concise") "CarriedArithmetic"),"theorem"),
((Name.str (Name.str (Name.str Name.anonymous "Concise") "CarriedArithmetic") "state_arithmetic_valid"),(Name.str (Name.str Name.anonymous "Concise") "CarriedArithmetic"),"theorem")]

end CanonicalPairingAudit
open Lean Elab Command CanonicalPairingAudit in
run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Unexpected toolchain"
  let directory : System.FilePath := "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-kernel-pairing/canonical-audit-header-corrected"
  let env ← getEnv
  let conciseModule (m : Name) := m.toString == "Concise" || m.toString.startsWith "Concise."
  let localModule (m : Name) := conciseModule m || m.toString == "Drk" || m.toString.startsWith "Drk."
  let mut names : Array Name := #[]
  let mut localRows : Array Json := #[]
  let mut inventory : Array Json := #[]
  let mut allOwned : Array Json := #[]
  let mut ownedTheorems : Nat := 0
  let mut namespaceTheorems : Nat := 0
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let moduleName := env.header.moduleNames[idx]!
    let kind := (direct env n).kind
    let isTheorem :=  match info with | .thmInfo _ => true | _ => false
    if isTheorem && n.toString.startsWith "Concise." then
      namespaceTheorems := namespaceTheorems + 1
    if conciseModule moduleName then
      allOwned := allOwned.push <| Json.mkObj [("name", toJson n.toString),
        ("module", toJson moduleName.toString), ("kind", toJson kind)]
      if isTheorem then ownedTheorems := ownedTheorems + 1
    if modules.contains moduleName || changes.contains n then
      names := names.push n
      inventory := inventory.push <| Json.mkObj [("name", toJson n.toString),
        ("module", toJson moduleName.toString), ("kind", toJson kind)]
    unless localModule moduleName do continue
    let deps (e : Expr) := e.getUsedConstants.filterMap fun dep => do
      let i ← env.getModuleIdxFor? dep
      if localModule env.header.moduleNames[i]! then some dep.toString else none
    let body := info.value? (allowOpaque := true)
    let bodyDeps := match body with | some e => deps e | none => #[]
    localRows := localRows.push <| Json.mkObj [("name", toJson n.toString),
      ("module", toJson moduleName.toString), ("kind", toJson kind),
      ("body_available", toJson body.isSome), ("type_references", toJson (deps info.type)),
      ("body_references", toJson bodyDeps)]
  names := names.qsort Name.lt
  unless names.size == 91 && names == (expected.map (fun (n, _, _) => n)).qsort Name.lt do
    throwError "Focused declaration inventory differs: {names.size}"
  for (n, m, k) in expected do
    let some idx := env.getModuleIdxFor? n | throwError "Missing expected owner {n}"
    unless env.header.moduleNames[idx]! == m && (direct env n).kind == k do
      throwError "Unexpected owner or kind {n}"
  unless allOwned.size == 4339 && localRows.size == 10982 &&
      namespaceTheorems == 2925 && ownedTheorems == 3132 do
    throwError "Global census differs: {allOwned.size}/{localRows.size}/{namespaceTheorems}/{ownedTheorems}"
  let conciseModules := env.header.moduleNames.filter conciseModule
  unless conciseModules.size == 119 do throwError "Wrong source module count {conciseModules.size}"
  IO.FS.writeFile (directory / "compiled-inventory.json") (Json.arr inventory).pretty
  IO.FS.writeFile (directory / "all-owned-inventory.json") (Json.arr allOwned).pretty
  IO.FS.writeFile (directory / "local-references-raw.json") (Json.arr localRows).pretty
  IO.FS.writeFile (directory / "imported-modules.json")
    (Json.pretty <| toJson (env.header.moduleNames.map Name.toString))
  IO.FS.writeFile (directory / "census.json") (Json.pretty <| Json.mkObj [
    ("status", toJson "passed"), ("concise_modules", toJson conciseModules.size),
    ("owned_declarations", toJson allOwned.size), ("local_graph_rows", toJson localRows.size),
    ("namespace_theorems", toJson namespaceTheorems), ("owned_theorems", toJson ownedTheorems),
    ("fresh_axiom_queries_planned", toJson names.size),
    ("full_main_axiom_audit_claimed", toJson false)])
  let graph := buildGraph env names
  let memo := collectAll graph
  let mut graphRows : Array Json := #[]
  for n in graph.names do
    let node := (graph.nodes.find? n).getD ⟨#[], false, "missing"⟩
    unless node.kind != "missing" do throwError "Missing checked constant {n}"
    let info := env.checked.get.find? n
    let typeRefs := (info.map fun i => i.type.getUsedConstants).getD #[]
    let bodyRefs := ((info.bind fun i => i.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    graphRows := graphRows.push <| Json.mkObj [("name", toJson n.toString),
      ("kind", toJson node.kind), ("dependencies", toJson (node.dependencies.map Name.toString)),
      ("type_references", toJson (typeRefs.map Name.toString)),
      ("body_references", toJson (bodyRefs.map Name.toString))]
  IO.FS.writeFile (directory / "full-imported-graph.json") (Json.arr graphRows).pretty
  let mut rows : Array Json := #[]
  for n in names do
    let some idx := env.getModuleIdxFor? n | throwError "Missing queried owner {n}"
    let builtin := (← collectAxioms n).qsort Name.lt
    let cached := sorted memo n
    unless builtin == cached do throwError "Builtin/memo mismatch {n}"
    unless builtin.all (#[`propext, `Quot.sound, `Classical.choice].contains ·) do
      throwError "Unexpected axiom {n}: {builtin}"
    rows := rows.push <| Json.mkObj [("name", toJson n.toString),
      ("module", toJson env.header.moduleNames[idx]!.toString), ("kind", toJson (direct env n).kind),
      ("builtin_axioms", toJson (builtin.map Name.toString)),
      ("memoized_axioms", toJson (cached.map Name.toString)), ("equal", toJson true)]
    IO.FS.writeFile (directory / "owned-progress.json") (Json.arr rows).pretty
  IO.FS.writeFile (directory / "owned-axioms.json") (Json.pretty <| Json.mkObj [
    ("status", toJson "passed"), ("owned_count", toJson names.size), ("rows", Json.arr rows),
    ("full_graph_nodes", toJson graph.names.size), ("full_graph_edges", toJson graph.edgeCount),
    ("lean_version", toJson Lean.versionString), ("lean_githash", toJson Lean.githash),
    ("scope", toJson "Fresh builtin/memo equality for all69 owners of six new math modules, all16 owners of the split incidence bridge, and six changed public arithmetic/carried roots. The global4339 declaration census and full local graph are fresh, but no all4339 builtin AX audit is claimed here.")])
  logInfo m!"Fresh119-module census/local graph; all {names.size} focused builtin/memo queries passed"
