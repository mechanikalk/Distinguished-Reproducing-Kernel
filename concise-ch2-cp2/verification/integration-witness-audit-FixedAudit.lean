import Lean
import Concise.CubicCertificate
import Concise.ProductSolution
import Concise.CompatibleCertificate
import Concise.IncidenceSolution
import Concise.SignedIncidenceSolution
import Concise.FieldIncidenceSolution
import Concise.ProjectionSolution
import Concise.PowerCertificateSemantics
import Concise.ProjectorCertificateSemantics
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
open Lean Elab Command ConciseAuditMemo
partial def hasNewWitness (e : Expr) : Bool :=
  let here := e.getAppFn.isConstOf ``Exists.intro && e.getAppArgs.size == 4 &&
    e.getAppArgs[2]!.getAppFn.isConstOf `Concise.ConstructiveEncoders.encodeTraceProof
  here || match e with
    | .app f a => hasNewWitness f || hasNewWitness a
    | .lam _ t b _ | .forallE _ t b _ => hasNewWitness t || hasNewWitness b
    | .letE _ t v b _ => hasNewWitness t || hasNewWitness v || hasNewWitness b
    | .mdata _ b | .proj _ _ b => hasNewWitness b
    | _ => false
run_cmd do
  let env ← getEnv
  let executableSpecs : Array (Name × Array Name) := #[(`Concise.CubicCertificate.certificateCode, #[`Concise.ConstructiveEncoders.encodeTraceProof, `Concise.CubicCertificate.certificate, `Concise.CubicCertificate.coefficientCertificates]), (`Concise.ProductSolution.code, #[`Concise.ConstructiveEncoders.encodeTraceProof, `Concise.CubicCheckerBridge.proof]), (`Concise.ProductSolution.jointCode, #[`Concise.ConstructiveEncoders.encodeTraceProof, `Concise.ProductSolution.code, `Concise.ProductSolution.jointCoreCertificate]), (`Concise.CompatibleCertificate.code, #[`Concise.ConstructiveEncoders.encodeTraceProof, `Concise.CompatibleCertificate.certificate, `Concise.CompatibleCertificate.atomCertificate]), (`Concise.IncidenceSolution.jointCode, #[`Concise.ConstructiveEncoders.encodeTraceProof, `Concise.ProductSolution.code, `Concise.IncidenceSolution.jointCoreCertificate]), (`Concise.SignedIncidenceSolution.jointCode, #[`Concise.ConstructiveEncoders.encodeTraceProof, `Concise.ProductSolution.code, `Concise.SignedIncidenceSolution.jointCoreCertificate]), (`Concise.FieldIncidenceSolution.jointCode, #[`Concise.ConstructiveEncoders.encodeTraceProof, `Concise.ProductSolution.code, `Concise.FieldIncidenceSolution.jointCoreCertificate]), (`Concise.ProjectionSolution.code, #[`Concise.ConstructiveEncoders.encodeTraceProof, `Concise.ProductSolution.code, `Concise.ProjectionCoefficientCore.certificate]), (`Concise.PowerCertificateSemantics.code, #[`Concise.ConstructiveEncoders.encodeTraceProof, `Concise.ProductSolution.code, `Concise.PowerCertificateCore.certificate]), (`Concise.ProjectorCertificateSemantics.code, #[`Concise.ConstructiveEncoders.encodeTraceProof, `Concise.ProductSolution.code, `Concise.ProjectorCertificateCore.certificate])]
  let bridgeSpecs : Array (Name × Array Name) := #[(`Concise.ConstructiveWitness.decode_encoded, #[`Concise.ConstructiveCodecs.decodeTraceProof, `Concise.ConstructiveEncoders.encodeTraceProof, `Concise.ConstructiveEncoders.encodeTraceProof_eq, `Drk.Logicality.NativeArithmetic.decode_encodeTraceProof]), (`Concise.ConstructiveWitness.decode_children_encoded, #[`Concise.ConstructiveCodecs.decodeTraceChildren, `Concise.ConstructiveEncoders.encodeTraceChildren, `Drk.Logicality.NativeArithmetic.decode_encodeTraceChildren]), (`Concise.ConstructiveWitness.check_encoded, #[`Concise.ConstructiveCodecs.checkTraceProofCode, `Concise.ConstructiveTraceChecker.check, `Concise.ConstructiveWitness.decode_encoded]), (`Concise.ConstructiveWitness.accepted_encoded, #[`Concise.ConstructiveWitness.check_encoded, `Concise.ConstructiveTraceChecker.accepted_exactly]), (`Concise.ConstructiveWitness.legacy_accepts_encoded, #[`Concise.ConstructiveEncoders.encodeTraceProof_eq, `Drk.Logicality.NativeArithmetic.checkTraceProofCode_encode]), (`Concise.CubicCertificate.certificateCode_eq_legacy, #[`Concise.ConstructiveEncoders.encodeTraceProof, `Concise.ConstructiveEncoders.encodeTraceProof_eq, `Drk.Logicality.NativeArithmetic.encodeTraceProof]), (`Concise.ProductSolution.code_eq_legacy, #[`Concise.ConstructiveEncoders.encodeTraceProof, `Concise.ConstructiveEncoders.encodeTraceProof_eq, `Drk.Logicality.NativeArithmetic.encodeTraceProof]), (`Concise.CompatibleCertificate.code_eq_legacy, #[`Concise.ConstructiveEncoders.encodeTraceProof, `Concise.ConstructiveEncoders.encodeTraceProof_eq, `Drk.Logicality.NativeArithmetic.encodeTraceProof]), (`Concise.CompatibleCertificate.equalityFormula_indices, #[`Concise.CompatibleCertificate.equalityFormula, `Concise.CompatibleCertificate.atomEquality]), (`Concise.CompatibleCertificate.certificate_indices, #[`Concise.CompatibleCertificate.certificate, `Concise.CompatibleCertificate.atomCertificate])]
  let consumerSpecs : Array (Name × Array Name) := #[(`Concise.SolutionMembership.supported_source_iff, #[`Concise.ConstructiveEncoders.encodeTraceProof, `Concise.ConstructiveWitness.legacy_accepts_encoded, `Drk.Logicality.NativeArithmetic.traceSupported_complete, `Concise.SolutionMembership.proofMember_iff]), (`Concise.CubicCertificate.certificateCode_accepted, #[`Concise.ConstructiveWitness.legacy_accepts_encoded, `Concise.CubicCertificate.certificate_infers]), (`Concise.CubicCheckerBridge.certificateCode_accepted_from_core, #[`Concise.ConstructiveWitness.legacy_accepts_encoded, `Concise.CubicCheckerBridge.certificate_accepted_from_core]), (`Concise.ProductSolution.code_accepted, #[`Concise.ConstructiveWitness.legacy_accepts_encoded, `Concise.CubicCheckerBridge.check_compatibility]), (`Concise.CompatibleCertificate.generated_code_accepted_iff, #[`Concise.ConstructiveWitness.legacy_accepts_encoded, `Concise.CompatibleCertificate.geometric_of_accepted, `Concise.CompatibleCertificate.certificate_infers]), (`Concise.CompatibleCertificate.distributivity_accepted, #[`Concise.ConstructiveWitness.legacy_accepts_encoded, `Concise.CompatibleCertificate.certificate_infers]), (`Concise.CompatibleCertificate.dual_distributivity_accepted, #[`Concise.ConstructiveWitness.legacy_accepts_encoded, `Concise.CompatibleCertificate.certificate_infers])]
  let forbidden : Array Name := #[`Drk.Logicality.NativeArithmetic.encodeTraceProof, `Drk.Logicality.NativeArithmetic.encodeTraceChildren, `Drk.Logicality.NativeArithmetic.decodeTraceProof, `Drk.Logicality.NativeArithmetic.decodeTraceChildren, `Drk.Logicality.NativeArithmetic.decodeNProof, `Drk.Logicality.NativeArithmetic.decodeNFormula, `Drk.Logicality.NativeArithmetic.checkTraceProofCode, `Drk.Logicality.NativeArithmetic.checkTraceProof, `Drk.Logicality.NativeArithmetic.inferTraceProof, `Drk.Logicality.NativeArithmetic.checkTraceChildren, `Drk.Logicality.NativeArithmetic.inferNProof, `Drk.Logicality.NativeArithmetic.inferAProof, `Drk.Logicality.NativeArithmetic.checkClosed, `Drk.Logicality.NativeArithmetic.checkClosedNe, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds]
  let mut routes : Array Json := #[]
  for (root,required) in executableSpecs do
    let g := buildGraph env #[root]
    let axs ← collectAxioms root
    unless axs.isEmpty && g.axioms.isEmpty do throwError "Executable {root} has axioms {axs}/{g.axioms}"
    for n in required do unless g.nodes.contains n do throwError "Missing executable route {root} → {n}"
    for n in forbidden do if g.nodes.contains n then throwError "Forbidden executable route {root} → {n}"
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("kind",toJson "executable"),
      ("nodes",toJson g.nodes.size),("axioms",toJson (axs.map Name.toString)),("required",toJson (required.map Name.toString)),
      ("forbidden",toJson (forbidden.map Name.toString)),("passed",toJson true)])
  for (root,required) in bridgeSpecs ++ consumerSpecs do
    let g := buildGraph env #[root]
    for n in required do unless g.nodes.contains n do throwError "Missing proof route {root} → {n}"
    for ax in g.axioms do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "Unexpected axiom {root} → {ax}"
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("kind",toJson "proof"),
      ("nodes",toJson g.nodes.size),("axioms",toJson (g.axioms.map Name.toString)),("required",toJson (required.map Name.toString)),("passed",toJson true)])
  let directRoots : Array Name := #[`Concise.CubicCertificate.certificateCode, `Concise.ProductSolution.code, `Concise.CompatibleCertificate.code, `Concise.SolutionMembership.supported_source_iff]
  for root in directRoots do
    let some info := env.checked.get.find? root | throwError "Missing root {root}"
    let value := match info with | .defnInfo v => v.value | .thmInfo v => v.value | _ => default
    unless value.getUsedConstants.contains `Concise.ConstructiveEncoders.encodeTraceProof do
      throwError "New encoder is not a direct body reference in {root}"
  let some (.thmInfo support) := env.checked.get.find? `Concise.SolutionMembership.supported_source_iff |
    throwError "Missing supported_source_iff"
  unless hasNewWitness support.value do throwError "Supported source lacks literal new-encoder existential witness"
  IO.FS.writeFile "/private/tmp/CH2WitnessAudit/fixed-routes.json" (Json.arr routes).pretty
  IO.FS.writeFile "/private/tmp/CH2WitnessAudit/fixed-direct-witness.json"
    (Json.mkObj [("direct_roots",toJson (directRoots.map Name.toString)),("literal_Exists_intro_new_encoder",toJson true)]).pretty
  let mut owned : Array Json := #[]
  for (n,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless env.header.moduleNames[idx]! == `Concise.ConstructiveWitness do continue
    let axs ← collectAxioms n
    for ax in axs do unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "Unexpected helper axiom {n}: {ax}"
    owned := owned.push (Json.mkObj [("name",toJson n.toString),("axioms",toJson (axs.map Name.toString)),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other"))])
  unless owned.size == 5 do throwError "Unexpected helper declaration count {owned.size}"
  IO.FS.writeFile "/private/tmp/CH2WitnessAudit/fixed-helper-owned-axioms.json" (Json.arr owned).pretty
  logInfo m!"{executableSpecs.size} executable roots []; {bridgeSpecs.size} bridges; {consumerSpecs.size} consumers; exact existential witness; all 5 helper axioms audited"
set_option pp.universes true
#check @Concise.CubicCertificate.certificateCode
#check @Concise.ProductSolution.code
#check @Concise.ProductSolution.jointCode
#check @Concise.CompatibleCertificate.code
#check @Concise.IncidenceSolution.jointCode
#check @Concise.SignedIncidenceSolution.jointCode
#check @Concise.FieldIncidenceSolution.jointCode
#check @Concise.ProjectionSolution.code
#check @Concise.PowerCertificateSemantics.code
#check @Concise.ProjectorCertificateSemantics.code
#check @Concise.ConstructiveWitness.decode_encoded
#check @Concise.ConstructiveWitness.decode_children_encoded
#check @Concise.ConstructiveWitness.check_encoded
#check @Concise.ConstructiveWitness.accepted_encoded
#check @Concise.ConstructiveWitness.legacy_accepts_encoded
#check @Concise.CubicCertificate.certificateCode_eq_legacy
#check @Concise.ProductSolution.code_eq_legacy
#check @Concise.CompatibleCertificate.code_eq_legacy

example : Concise.ProductSolution.jointCode = Drk.Logicality.NativeArithmetic.encodeTraceProof
    (Concise.CubicCheckerBridge.proof Concise.ProductSolution.jointCoreCertificate) :=
  Concise.ProductSolution.code_eq_legacy _
example : Concise.IncidenceSolution.jointCode = Drk.Logicality.NativeArithmetic.encodeTraceProof
    (Concise.CubicCheckerBridge.proof Concise.IncidenceSolution.jointCoreCertificate) :=
  Concise.ProductSolution.code_eq_legacy _
example : Concise.SignedIncidenceSolution.jointCode = Drk.Logicality.NativeArithmetic.encodeTraceProof
    (Concise.CubicCheckerBridge.proof Concise.SignedIncidenceSolution.jointCoreCertificate) :=
  Concise.ProductSolution.code_eq_legacy _
example : Concise.FieldIncidenceSolution.jointCode = Drk.Logicality.NativeArithmetic.encodeTraceProof
    (Concise.CubicCheckerBridge.proof Concise.FieldIncidenceSolution.jointCoreCertificate) :=
  Concise.ProductSolution.code_eq_legacy _
example : Concise.ProjectionSolution.code = Drk.Logicality.NativeArithmetic.encodeTraceProof
    (Concise.CubicCheckerBridge.proof Concise.ProjectionCoefficientCore.certificate) :=
  Concise.ProductSolution.code_eq_legacy _
example : Concise.ProjectorCertificateSemantics.code = Drk.Logicality.NativeArithmetic.encodeTraceProof
    (Concise.CubicCheckerBridge.proof Concise.ProjectorCertificateCore.certificate) :=
  Concise.ProductSolution.code_eq_legacy _
example (n : Nat) : Concise.PowerCertificateSemantics.code n = Drk.Logicality.NativeArithmetic.encodeTraceProof
    (Concise.CubicCheckerBridge.proof (Concise.PowerCertificateCore.certificate n)) :=
  Concise.ProductSolution.code_eq_legacy _

#check @Concise.CompatibleCertificate.equalityFormula_indices
#check @Concise.CompatibleCertificate.certificate_indices
