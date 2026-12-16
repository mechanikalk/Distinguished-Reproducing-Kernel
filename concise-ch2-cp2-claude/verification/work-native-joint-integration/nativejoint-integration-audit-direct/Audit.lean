import NativeJoint
import NativeJointAdjointCertificate
import NativeJointAdjointCertificateMeaning
import NativeJointBooleanChecker
import NativeJointBooleanCheckerEquivalence
import NativeJointBooleanCheckerSoundness
import NativeJointBooleanProofCodecs
import NativeJointCertificateBuilders
import NativeJointCheckedMeaning
import NativeJointCodecs
import NativeJointCombinedCore
import NativeJointCompanionCertificate
import NativeJointComplexRules
import NativeJointCompositionalAccepted
import NativeJointCompositionalChunk000
import NativeJointCompositionalChunk001
import NativeJointCompositionalChunk002
import NativeJointCompositionalChunk003
import NativeJointCompositionalChunk004
import NativeJointCompositionalChunk005
import NativeJointCompositionalChunk006
import NativeJointCompositionalChunk007
import NativeJointCompositionalChunk008
import NativeJointCompositionalChunk009
import NativeJointCompositionalChunk010
import NativeJointCompositionalChunk011
import NativeJointCompositionalChunk012
import NativeJointCompositionalChunk013
import NativeJointCompositionalChunk014
import NativeJointCompositionalChunk015
import NativeJointCompositionalChunk016
import NativeJointCompositionalChunk017
import NativeJointCompositionalChunk018
import NativeJointCompositionalChunk019
import NativeJointCompositionalChunk020
import NativeJointCompositionalChunk021
import NativeJointCompositionalChunk022
import NativeJointCompositionalChunk023
import NativeJointCompositionalChunk024
import NativeJointCompositionalChunk025
import NativeJointCompositionalChunk026
import NativeJointCompositionalChunk027
import NativeJointCompositionalChunk028
import NativeJointCompositionalChunk029
import NativeJointCompositionalChunk030
import NativeJointCompositionalChunk031
import NativeJointCompositionalChunk032
import NativeJointCompositionalChunk033
import NativeJointCompositionalChunk034
import NativeJointCompositionalChunk035
import NativeJointCompositionalIdentity
import NativeJointComputationInference
import NativeJointComputationRules
import NativeJointDecidable
import NativeJointDerivation
import NativeJointElaboration
import NativeJointElaborationCorrect
import NativeJointExtendedCodecs
import NativeJointExtensible
import NativeJointExtensibleChecker
import NativeJointFiniteAdjointCertificate
import NativeJointFiniteAdjointCertificateMeaning
import NativeJointFiniteInference
import NativeJointFiniteRules
import NativeJointGenericSentence
import NativeJointMembership
import NativeJointNormalization
import NativeJointNormalizationInference
import NativeJointOperatorCertificate
import NativeJointOperatorCode
import NativeJointOperatorCubic
import NativeJointOperatorFieldBoundary
import NativeJointOperatorMeaning
import NativeJointOperatorMembership
import NativeJointOperatorReflectionCore
import NativeJointOperatorReflectionMeaning
import NativeJointOperatorReflectionQuotient
import NativeJointOperatorScalarsCore
import NativeJointOperatorScalarsCounterexample
import NativeJointOperatorScalarsMeaning
import NativeJointOperatorScalarsQuotient
import NativeJointQuarterTurnCertificate
import NativeJointQuarterTurnMeaning
import NativeJointRaw
import NativeJointRealScalarDiagnostic
import NativeJointReduction
import NativeJointReflectionCertificate
import NativeJointReflectionCode
import NativeJointReflectionMeaning
import NativeJointReflectionMembership
import NativeJointRelationModel
import NativeJointRuleCodecs
import NativeJointRuleUnion
import NativeJointScalarReflectionCore
import NativeJointScalarReflectionSemantics
import NativeJointSectionInterpretation
import NativeJointSentence
import NativeJointSentenceEquivalence
import NativeJointSentenceMeaning
import NativeJointSentenceReduction
import NativeJointSentenceSpecification
import NativeJointSentenceStaged
import NativeJointSourceModel
import NativeJointSpecificationCertificate
import NativeJointSpecificationCode
import NativeJointSpecificationLiteral
import NativeJointSpecificationMeaning
import NativeJointSpecificationMembership
import NativeJointSpecificationSolutionMembership
import NativeJointSpecificationSoundness
import NativeJointSpecificationStructuralAccepted
import NativeJointStructuralChecker
import NativeJointStructuralCheckerCorrect
import NativeJointStructuralComposition
import NativeJointStructuralCompositionMore
import NativeJointStructuralEquality
import NativeJointStructuralEqualityCorrect
import NativeJointSubstitution
import NativeJointSyntax
import NativeJointTypedMeaning
import NativeSectionRows
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NativeJointMainIntegrationAudit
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
  | some (.quotInfo v) => ⟨v.type.getUsedConstants, false, "quotient"⟩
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


end NativeJointMainIntegrationAudit

open Lean Elab Command NativeJointMainIntegrationAudit in
run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Unexpected toolchain"
  let some outputDirectory ← IO.getEnv "NATIVEJOINT_AUDIT_DIR" | throwError "Audit output directory is required"
  let directory : System.FilePath := outputDirectory
  let env ← getEnv
  IO.FS.writeFile (directory / "imported-modules.json") (Json.pretty <| toJson (env.header.moduleNames.map Name.toString))
  let historical := env.constants.toList.filterMap fun (n, info) => do
    match info with
    | .thmInfo _ => do
      let idx ← env.getModuleIdxFor? n
      let m := env.header.moduleNames[idx]!
      if m.toString.startsWith "Drk." then
        some <| Json.mkObj [("name",toJson n.toString),("module",toJson m.toString)]
      else none
    | _ => none
  IO.FS.writeFile (directory / "imported-drk-theorem-inventory.json") (Json.pretty <| toJson historical)
  let names := (env.constants.toList.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    if #[`NativeJoint, `NativeJointAdjointCertificate, `NativeJointAdjointCertificateMeaning, `NativeJointBooleanChecker, `NativeJointBooleanCheckerEquivalence, `NativeJointBooleanCheckerSoundness, `NativeJointBooleanProofCodecs, `NativeJointCertificateBuilders, `NativeJointCheckedMeaning, `NativeJointCodecs, `NativeJointCombinedCore, `NativeJointCompanionCertificate, `NativeJointComplexRules, `NativeJointCompositionalAccepted, `NativeJointCompositionalChunk000, `NativeJointCompositionalChunk001, `NativeJointCompositionalChunk002, `NativeJointCompositionalChunk003, `NativeJointCompositionalChunk004, `NativeJointCompositionalChunk005, `NativeJointCompositionalChunk006, `NativeJointCompositionalChunk007, `NativeJointCompositionalChunk008, `NativeJointCompositionalChunk009, `NativeJointCompositionalChunk010, `NativeJointCompositionalChunk011, `NativeJointCompositionalChunk012, `NativeJointCompositionalChunk013, `NativeJointCompositionalChunk014, `NativeJointCompositionalChunk015, `NativeJointCompositionalChunk016, `NativeJointCompositionalChunk017, `NativeJointCompositionalChunk018, `NativeJointCompositionalChunk019, `NativeJointCompositionalChunk020, `NativeJointCompositionalChunk021, `NativeJointCompositionalChunk022, `NativeJointCompositionalChunk023, `NativeJointCompositionalChunk024, `NativeJointCompositionalChunk025, `NativeJointCompositionalChunk026, `NativeJointCompositionalChunk027, `NativeJointCompositionalChunk028, `NativeJointCompositionalChunk029, `NativeJointCompositionalChunk030, `NativeJointCompositionalChunk031, `NativeJointCompositionalChunk032, `NativeJointCompositionalChunk033, `NativeJointCompositionalChunk034, `NativeJointCompositionalChunk035, `NativeJointCompositionalIdentity, `NativeJointComputationInference, `NativeJointComputationRules, `NativeJointDecidable, `NativeJointDerivation, `NativeJointElaboration, `NativeJointElaborationCorrect, `NativeJointExtendedCodecs, `NativeJointExtensible, `NativeJointExtensibleChecker, `NativeJointFiniteAdjointCertificate, `NativeJointFiniteAdjointCertificateMeaning, `NativeJointFiniteInference, `NativeJointFiniteRules, `NativeJointGenericSentence, `NativeJointMembership, `NativeJointNormalization, `NativeJointNormalizationInference, `NativeJointOperatorCertificate, `NativeJointOperatorCode, `NativeJointOperatorCubic, `NativeJointOperatorFieldBoundary, `NativeJointOperatorMeaning, `NativeJointOperatorMembership, `NativeJointOperatorReflectionCore, `NativeJointOperatorReflectionMeaning, `NativeJointOperatorReflectionQuotient, `NativeJointOperatorScalarsCore, `NativeJointOperatorScalarsCounterexample, `NativeJointOperatorScalarsMeaning, `NativeJointOperatorScalarsQuotient, `NativeJointQuarterTurnCertificate, `NativeJointQuarterTurnMeaning, `NativeJointRaw, `NativeJointRealScalarDiagnostic, `NativeJointReduction, `NativeJointReflectionCertificate, `NativeJointReflectionCode, `NativeJointReflectionMeaning, `NativeJointReflectionMembership, `NativeJointRelationModel, `NativeJointRuleCodecs, `NativeJointRuleUnion, `NativeJointScalarReflectionCore, `NativeJointScalarReflectionSemantics, `NativeJointSectionInterpretation, `NativeJointSentence, `NativeJointSentenceEquivalence, `NativeJointSentenceMeaning, `NativeJointSentenceReduction, `NativeJointSentenceSpecification, `NativeJointSentenceStaged, `NativeJointSourceModel, `NativeJointSpecificationCertificate, `NativeJointSpecificationCode, `NativeJointSpecificationLiteral, `NativeJointSpecificationMeaning, `NativeJointSpecificationMembership, `NativeJointSpecificationSolutionMembership, `NativeJointSpecificationSoundness, `NativeJointSpecificationStructuralAccepted, `NativeJointStructuralChecker, `NativeJointStructuralCheckerCorrect, `NativeJointStructuralComposition, `NativeJointStructuralCompositionMore, `NativeJointStructuralEquality, `NativeJointStructuralEqualityCorrect, `NativeJointSubstitution, `NativeJointSyntax, `NativeJointTypedMeaning, `NativeSectionRows].contains env.header.moduleNames[idx]! then some n else none).toArray.qsort Name.lt
  let planned : Array Name := #[`NativeJoint, `NativeJointAdjointCertificate, `NativeJointAdjointCertificateMeaning, `NativeJointBooleanChecker, `NativeJointBooleanCheckerEquivalence, `NativeJointBooleanCheckerSoundness, `NativeJointBooleanProofCodecs, `NativeJointCertificateBuilders, `NativeJointCheckedMeaning, `NativeJointCodecs, `NativeJointCombinedCore, `NativeJointCompanionCertificate, `NativeJointComplexRules, `NativeJointCompositionalAccepted, `NativeJointCompositionalChunk000, `NativeJointCompositionalChunk001, `NativeJointCompositionalChunk002, `NativeJointCompositionalChunk003, `NativeJointCompositionalChunk004, `NativeJointCompositionalChunk005, `NativeJointCompositionalChunk006, `NativeJointCompositionalChunk007, `NativeJointCompositionalChunk008, `NativeJointCompositionalChunk009, `NativeJointCompositionalChunk010, `NativeJointCompositionalChunk011, `NativeJointCompositionalChunk012, `NativeJointCompositionalChunk013, `NativeJointCompositionalChunk014, `NativeJointCompositionalChunk015, `NativeJointCompositionalChunk016, `NativeJointCompositionalChunk017, `NativeJointCompositionalChunk018, `NativeJointCompositionalChunk019, `NativeJointCompositionalChunk020, `NativeJointCompositionalChunk021, `NativeJointCompositionalChunk022, `NativeJointCompositionalChunk023, `NativeJointCompositionalChunk024, `NativeJointCompositionalChunk025, `NativeJointCompositionalChunk026, `NativeJointCompositionalChunk027, `NativeJointCompositionalChunk028, `NativeJointCompositionalChunk029, `NativeJointCompositionalChunk030, `NativeJointCompositionalChunk031, `NativeJointCompositionalChunk032, `NativeJointCompositionalChunk033, `NativeJointCompositionalChunk034, `NativeJointCompositionalChunk035, `NativeJointCompositionalIdentity, `NativeJointComputationInference, `NativeJointComputationRules, `NativeJointDecidable, `NativeJointDerivation, `NativeJointElaboration, `NativeJointElaborationCorrect, `NativeJointExtendedCodecs, `NativeJointExtensible, `NativeJointExtensibleChecker, `NativeJointFiniteAdjointCertificate, `NativeJointFiniteAdjointCertificateMeaning, `NativeJointFiniteInference, `NativeJointFiniteRules, `NativeJointGenericSentence, `NativeJointMembership, `NativeJointNormalization, `NativeJointNormalizationInference, `NativeJointOperatorCertificate, `NativeJointOperatorCode, `NativeJointOperatorCubic, `NativeJointOperatorFieldBoundary, `NativeJointOperatorMeaning, `NativeJointOperatorMembership, `NativeJointOperatorReflectionCore, `NativeJointOperatorReflectionMeaning, `NativeJointOperatorReflectionQuotient, `NativeJointOperatorScalarsCore, `NativeJointOperatorScalarsCounterexample, `NativeJointOperatorScalarsMeaning, `NativeJointOperatorScalarsQuotient, `NativeJointQuarterTurnCertificate, `NativeJointQuarterTurnMeaning, `NativeJointRaw, `NativeJointRealScalarDiagnostic, `NativeJointReduction, `NativeJointReflectionCertificate, `NativeJointReflectionCode, `NativeJointReflectionMeaning, `NativeJointReflectionMembership, `NativeJointRelationModel, `NativeJointRuleCodecs, `NativeJointRuleUnion, `NativeJointScalarReflectionCore, `NativeJointScalarReflectionSemantics, `NativeJointSectionInterpretation, `NativeJointSentence, `NativeJointSentenceEquivalence, `NativeJointSentenceMeaning, `NativeJointSentenceReduction, `NativeJointSentenceSpecification, `NativeJointSentenceStaged, `NativeJointSourceModel, `NativeJointSpecificationCertificate, `NativeJointSpecificationCode, `NativeJointSpecificationLiteral, `NativeJointSpecificationMeaning, `NativeJointSpecificationMembership, `NativeJointSpecificationSolutionMembership, `NativeJointSpecificationSoundness, `NativeJointSpecificationStructuralAccepted, `NativeJointStructuralChecker, `NativeJointStructuralCheckerCorrect, `NativeJointStructuralComposition, `NativeJointStructuralCompositionMore, `NativeJointStructuralEquality, `NativeJointStructuralEqualityCorrect, `NativeJointSubstitution, `NativeJointSyntax, `NativeJointTypedMeaning, `NativeSectionRows]
  unless planned.all env.header.moduleNames.contains do throwError "Some planned modules were not imported"
  let moduleCounts := planned.map fun moduleName => Json.mkObj [
    ("module", toJson moduleName.toString),
    ("owned_declarations", toJson (names.filter fun n =>
      ((env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx]!).getD Name.anonymous == moduleName).size)]
  IO.FS.writeFile (directory / "module-ownership.json") (Json.pretty <| toJson moduleCounts)
  IO.FS.writeFile (directory / "compiled-inventory.json") (Json.pretty <| toJson (names.map Name.toString))
  unless names.size > 0 do throwError "Empty installed NativeJoint ownership inventory"
  let mut expressions : Array Json := #[]
  for n in names do
    let info := env.checked.get.find? n
    let typeHash := info.map fun i => (hash i.type).toNat
    let bodyHash := (info.bind fun i => i.value? (allowOpaque := true)).map fun e => (hash e).toNat
    expressions := expressions.push <| Json.mkObj [("name",toJson n.toString),
      ("type_expr_structural_hash",toJson typeHash),("body_expr_structural_hash",toJson bodyHash),
      ("universe_parameters",toJson (((info.map fun i => i.levelParams).getD []).map Name.toString))]
  IO.FS.writeFile (directory / "owned-expression-fingerprints.json") (Json.arr expressions).pretty
  let supplements : Array Name := #[]
  let graph := buildGraph env (names ++ supplements)
  let memo := collectAll graph
  let mut graphRows : Array Json := #[]
  for n in graph.names do
    let node := (graph.nodes.find? n).getD ⟨#[],false,"missing"⟩
    let info := env.checked.get.find? n
    let typeRefs := (info.map fun i => i.type.getUsedConstants).getD #[]
    let bodyRefs := ((info.bind fun i => i.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    graphRows := graphRows.push <| Json.mkObj [("name",toJson n.toString),("kind",toJson node.kind),
      ("module",toJson ((((env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx]!).getD Name.anonymous).toString)),
      ("dependencies",toJson (node.dependencies.map Name.toString)),
      ("type_references",toJson (typeRefs.map Name.toString)),
      ("body_references",toJson (bodyRefs.map Name.toString))]
  IO.FS.writeFile (directory / "full-graph.json") (Json.arr graphRows).pretty
  let mut rows : Array Json := #[]
  for n in names do
    let axes := (← collectAxioms n).qsort Name.lt
    let cached := sorted memo n
    unless axes == cached do throwError "Builtin/memo mismatch {n}"
    unless axes.all (fun a => #[`propext, `Quot.sound, `Classical.choice].contains a) do
      throwError "Unexpected axiom {n}: {axes}"
    rows := rows.push <| Json.mkObj [("name",toJson n.toString),
      ("kind",toJson (direct env n).kind),("module",toJson ((((env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx]!).getD Name.anonymous).toString)),("builtin_axioms",toJson (axes.map Name.toString)),
      ("memoized_axioms",toJson (cached.map Name.toString)),("equal",toJson true)]
    if rows.size % 512 == 0 || rows.size == names.size then
      IO.FS.writeFile (directory / "owned-progress.json") (Json.arr rows).pretty
  IO.FS.writeFile (directory / "owned-axioms.json") (Json.pretty <| Json.mkObj [
    ("status",toJson "passed"),("owned_count",toJson names.size),("rows",Json.arr rows),
    ("graph_nodes",toJson graph.names.size),("graph_edges",toJson graph.edgeCount)])
  logInfo m!"Audited {names.size} installed NativeJoint owners and exported {graph.names.size} full imported graph nodes"
