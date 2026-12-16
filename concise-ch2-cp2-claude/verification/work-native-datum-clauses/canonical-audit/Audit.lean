import Concise
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace CanonicalNativeAudit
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



def modules : Array Name := #[`Concise.NativeIdealCore,`Concise.NativeIdealSemantics,`Concise.NativeUniquePairCore,`Concise.NativeUniquePairSemantics,`Concise.NativeUniquePairCodecs,`Concise.NativeCompanionCore,`Concise.NativeCompanionMeaning,`Concise.NativeUniquePairInterpretation,`Concise.NativeUniquePairMembership,`Concise.NativeCompanionMembership]
def expected : Array (String × String × String) := #[
  ("Concise.NativeIdealCore.Equation","Concise.NativeIdealCore","definition"),
  ("Concise.NativeIdealCore.check","Concise.NativeIdealCore","definition"),
  ("Concise.NativeIdealCore.combination","Concise.NativeIdealCore","definition"),
  ("Concise.NativeIdealCore.diff","Concise.NativeIdealCore","definition"),
  ("Concise.NativeIdealCore.difference","Concise.NativeIdealCore","definition"),
  ("Concise.NativeIdealCore.extra_multiplier_rejected","Concise.NativeIdealCore","theorem"),
  ("Concise.NativeIdealCore.inverse_multiplier_accepted","Concise.NativeIdealCore","theorem"),
  ("Concise.NativeIdealCore.inverse_multiplier_without_guard_rejected","Concise.NativeIdealCore","theorem"),
  ("Concise.NativeIdealCore.missing_multiplier_rejected","Concise.NativeIdealCore","theorem"),
  ("Concise.NativeIdealCore.transitivity_accepted","Concise.NativeIdealCore","theorem"),
  ("Concise.NativeIdealCore.wrong_conclusion_rejected","Concise.NativeIdealCore","theorem"),
  ("Concise.NativeIdealCore.wrong_multiplier_rejected","Concise.NativeIdealCore","theorem"),
  ("Concise.NativeIdealSemantics.EqHolds","Concise.NativeIdealSemantics","definition"),
  ("Concise.NativeIdealSemantics.check_sound","Concise.NativeIdealSemantics","theorem"),
  ("Concise.NativeIdealSemantics.eqHolds_append","Concise.NativeIdealSemantics","theorem"),
  ("Concise.NativeIdealSemantics.eqHolds_cons","Concise.NativeIdealSemantics","theorem"),
  ("Concise.NativeIdealSemantics.eqHolds_nil","Concise.NativeIdealSemantics","theorem"),
  ("Concise.NativeIdealSemantics.eval_combination_zero","Concise.NativeIdealSemantics","theorem"),
  ("Concise.NativeIdealSemantics.eval_difference","Concise.NativeIdealSemantics","theorem"),
  ("Concise.NativeIdealCore.check.eq_1","Concise.NativeIdealSemantics","theorem"),
  ("Concise.NativeIdealCore.combination._sunfold","Concise.NativeIdealCore","definition"),
  ("Concise.NativeIdealCore.combination._unsafe_rec","Concise.NativeIdealCore","definition"),
  ("Concise.NativeIdealCore.combination.eq_1","Concise.NativeIdealSemantics","theorem"),
  ("Concise.NativeIdealCore.combination.eq_2","Concise.NativeIdealSemantics","theorem"),
  ("Concise.NativeIdealCore.combination.eq_3","Concise.NativeIdealSemantics","theorem"),
  ("Concise.NativeIdealCore.combination.eq_def","Concise.NativeIdealSemantics","theorem"),
  ("Concise.NativeIdealCore.combination.match_1","Concise.NativeIdealCore","definition"),
  ("Concise.NativeIdealCore.diff.eq_1","Concise.NativeIdealSemantics","theorem"),
  ("Concise.NativeIdealCore.difference.eq_1","Concise.NativeIdealSemantics","theorem"),
  ("_private.Concise.NativeIdealSemantics.0.Concise.NativeIdealCore.combination.match_1.eq_1","Concise.NativeIdealSemantics","theorem"),
  ("_private.Concise.NativeIdealSemantics.0.Concise.NativeIdealCore.combination.match_1.eq_2","Concise.NativeIdealSemantics","theorem"),
  ("_private.Concise.NativeIdealSemantics.0.Concise.NativeIdealCore.combination.match_1.eq_3","Concise.NativeIdealSemantics","theorem"),
  ("_private.Concise.NativeIdealSemantics.0.Concise.NativeIdealCore.combination.match_1.splitter","Concise.NativeIdealSemantics","definition"),
  ("Concise.NativeUniquePairCore.Certificate","Concise.NativeUniquePairCore","inductive"),
  ("Concise.NativeUniquePairCore.Problem","Concise.NativeUniquePairCore","inductive"),
  ("Concise.NativeUniquePairCore.check","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.checkExistence","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.equationTerms","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.scopeTerms","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.substitute","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.wellScoped","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Certificate._sizeOf_1","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Certificate._sizeOf_inst","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Certificate.casesOn","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Certificate.ctorIdx","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Certificate.existence","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Certificate.leftWitness","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Certificate.mk","Concise.NativeUniquePairCore","constructor"),
  ("Concise.NativeUniquePairCore.Certificate.noConfusion","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Certificate.noConfusionType","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Certificate.rec","Concise.NativeUniquePairCore","recursor"),
  ("Concise.NativeUniquePairCore.Certificate.recOn","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Certificate.rightWitness","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Certificate.uniqueLeft","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Certificate.uniqueRight","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Problem._sizeOf_1","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Problem._sizeOf_inst","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Problem.casesOn","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Problem.ctorIdx","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Problem.equations","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Problem.guards","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Problem.leftIndex","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Problem.mk","Concise.NativeUniquePairCore","constructor"),
  ("Concise.NativeUniquePairCore.Problem.noConfusion","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Problem.noConfusionType","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Problem.parameters","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Problem.premises","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Problem.rec","Concise.NativeUniquePairCore","recursor"),
  ("Concise.NativeUniquePairCore.Problem.recOn","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Problem.rightIndex","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.checkExistence._sunfold","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.checkExistence._unsafe_rec","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.checkExistence.match_1","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.equationTerms._sunfold","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.equationTerms._unsafe_rec","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.equationTerms.match_1","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.substitute._sunfold","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.substitute._unsafe_rec","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.substitute.match_1","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Certificate.mk._flat_ctor","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Certificate.mk.noConfusion","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Certificate.mk.sizeOf_spec","Concise.NativeUniquePairCore","theorem"),
  ("Concise.NativeUniquePairCore.Problem.mk._flat_ctor","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Problem.mk.noConfusion","Concise.NativeUniquePairCore","definition"),
  ("Concise.NativeUniquePairCore.Problem.mk.sizeOf_spec","Concise.NativeUniquePairCore","theorem"),
  ("Concise.NativeUniquePairSemantics.HoldsProblem","Concise.NativeUniquePairSemantics","definition"),
  ("Concise.NativeUniquePairSemantics.allParameters","Concise.NativeUniquePairSemantics","definition"),
  ("Concise.NativeUniquePairSemantics.allParameters_of_forall","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairSemantics.assignPair","Concise.NativeUniquePairSemantics","definition"),
  ("Concise.NativeUniquePairSemantics.checkExistence_sound","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairSemantics.check_matrix_sound","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairSemantics.check_sound","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairSemantics.equationTerms_mem","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairSemantics.evalMatrix","Concise.NativeUniquePairSemantics","definition"),
  ("Concise.NativeUniquePairSemantics.evalProblem","Concise.NativeUniquePairSemantics","definition"),
  ("Concise.NativeUniquePairSemantics.eval_assign_of_free","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairSemantics.eval_substitute","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairSemantics.independent_not_occurs","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.check.eq_1","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.checkExistence.eq_1","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.checkExistence.eq_2","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.checkExistence.eq_3","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.checkExistence.eq_def","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.equationTerms.eq_1","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.equationTerms.eq_2","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.equationTerms.eq_def","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.scopeTerms.eq_1","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.substitute.eq_1","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.substitute.eq_2","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.substitute.eq_3","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.substitute.eq_4","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.substitute.eq_5","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.substitute.eq_6","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.substitute.eq_7","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.substitute.eq_8","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.substitute.eq_def","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairCore.wellScoped.eq_1","Concise.NativeUniquePairSemantics","theorem"),
  ("Concise.NativeUniquePairSemantics.allParameters._sunfold","Concise.NativeUniquePairSemantics","definition"),
  ("Concise.NativeUniquePairSemantics.allParameters._unsafe_rec","Concise.NativeUniquePairSemantics","definition"),
  ("Concise.NativeUniquePairSemantics.allParameters.match_1","Concise.NativeUniquePairSemantics","definition"),
  ("Concise.NativeUniquePairSemantics.assignPair.eq_1","Concise.NativeUniquePairSemantics","theorem"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.checkExistence.match_1.eq_1","Concise.NativeUniquePairSemantics","theorem"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.checkExistence.match_1.eq_2","Concise.NativeUniquePairSemantics","theorem"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.checkExistence.match_1.eq_3","Concise.NativeUniquePairSemantics","theorem"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.checkExistence.match_1.splitter","Concise.NativeUniquePairSemantics","definition"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.equationTerms.match_1.eq_1","Concise.NativeUniquePairSemantics","theorem"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.equationTerms.match_1.eq_2","Concise.NativeUniquePairSemantics","theorem"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.equationTerms.match_1.splitter","Concise.NativeUniquePairSemantics","definition"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.substitute.match_1.eq_1","Concise.NativeUniquePairSemantics","theorem"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.substitute.match_1.eq_2","Concise.NativeUniquePairSemantics","theorem"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.substitute.match_1.eq_3","Concise.NativeUniquePairSemantics","theorem"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.substitute.match_1.eq_4","Concise.NativeUniquePairSemantics","theorem"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.substitute.match_1.eq_5","Concise.NativeUniquePairSemantics","theorem"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.substitute.match_1.eq_6","Concise.NativeUniquePairSemantics","theorem"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.substitute.match_1.eq_7","Concise.NativeUniquePairSemantics","theorem"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.substitute.match_1.eq_8","Concise.NativeUniquePairSemantics","theorem"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.substitute.match_1.splitter","Concise.NativeUniquePairSemantics","definition"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.checkExistence.match_1.splitter._sparseCasesOn_4","Concise.NativeUniquePairSemantics","definition"),
  ("_private.Concise.NativeUniquePairSemantics.0.Concise.NativeUniquePairCore.checkExistence.match_1.splitter._sparseCasesOn_5","Concise.NativeUniquePairSemantics","definition"),
  ("Concise.NativeUniquePairCodecs.CertificateWire","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Equation","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.ProblemWire","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.certificateCodec","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.certificateFromWire","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.certificateToWire","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.certificateWireCodec","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.certificate_wire_roundtrip","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.checkCode","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.checkCode_decoded","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.checkCode_encoded","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.checkCode_problem","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.decodeCertificate","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.decodeCertificate_encode","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.decodeProblem","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.decodeProblem_encode","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.encodeCertificate","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.encodeCertificate_injective","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.encodeProblem","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.encodeProblem_injective","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.equationCodec","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.problemCodec","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.problemFromWire","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.problemToWire","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.problemWireCodec","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.problem_wire_roundtrip","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.Codec","Concise.NativeUniquePairCodecs","inductive"),
  ("Concise.NativeUniquePairCodecs.Tokens.decode","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.decode_encode","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.decode_suffix","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.encode","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.encode_injective","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.index","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.list","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.listBody","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.listBody_bounded","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.map","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.pair","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.parseMany","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.parseMany_listBody","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.tag","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.term","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.certificateCodec._proof_1","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.checkCode.match_1","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.problemCodec._proof_1","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.Codec._sizeOf_1","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.Codec._sizeOf_inst","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.Codec.bounded","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.Codec.casesOn","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.Codec.ctorIdx","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.Codec.mk","Concise.NativeUniquePairCodecs","constructor"),
  ("Concise.NativeUniquePairCodecs.Tokens.Codec.noConfusion","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.Codec.noConfusionType","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.Codec.parse","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.Codec.rec","Concise.NativeUniquePairCodecs","recursor"),
  ("Concise.NativeUniquePairCodecs.Tokens.Codec.recOn","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.Codec.roundtrip","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.Codec.tokens","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.list._proof_1","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.list._proof_2","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.list.match_1","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.listBody._sunfold","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.listBody._unsafe_rec","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.listBody.match_1","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.map._proof_1","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.map._proof_2","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.pair._proof_1","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.pair._proof_2","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.pair.match_1","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.pair.match_3","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.parseMany._sunfold","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.parseMany._unsafe_rec","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.parseMany.match_1","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.parseMany.match_3","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.parseMany.match_5","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.tag._proof_1","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.tag._proof_2","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.tag.match_1","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.term._proof_1","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeUniquePairCodecs.Tokens.Codec.mk._flat_ctor","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.Codec.mk.noConfusion","Concise.NativeUniquePairCodecs","definition"),
  ("Concise.NativeUniquePairCodecs.Tokens.Codec.mk.sizeOf_spec","Concise.NativeUniquePairCodecs","theorem"),
  ("Concise.NativeCompanionCore.a","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.accepted","Concise.NativeCompanionCore","theorem"),
  ("Concise.NativeCompanionCore.aliasedIndices","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.aliasedIndices_rejected","Concise.NativeCompanionCore","theorem"),
  ("Concise.NativeCompanionCore.b","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.capturedPremise_rejected","Concise.NativeCompanionCore","theorem"),
  ("Concise.NativeCompanionCore.capturedProblem","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.certificate","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.delta","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.determinant","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.first","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.m0","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.m1","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.missingUnit_rejected","Concise.NativeCompanionCore","theorem"),
  ("Concise.NativeCompanionCore.noUnitCertificate","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.noUnitProblem","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.norm","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.orthogonal","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.problem","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.second","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.sub","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.wrongMultiplier","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.wrongMultiplier_rejected","Concise.NativeCompanionCore","theorem"),
  ("Concise.NativeCompanionCore.wrongSign","Concise.NativeCompanionCore","definition"),
  ("Concise.NativeCompanionCore.wrongSign_rejected","Concise.NativeCompanionCore","theorem"),
  ("Concise.NativeCompanionMeaning.CompanionRelation","Concise.NativeCompanionMeaning","definition"),
  ("Concise.NativeCompanionMeaning.CoordinateStatement","Concise.NativeCompanionMeaning","definition"),
  ("Concise.NativeCompanionMeaning.FullStatement","Concise.NativeCompanionMeaning","definition"),
  ("Concise.NativeCompanionMeaning.coordinate_unit_iff","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionMeaning.coordinates_iff_full","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionMeaning.eval_problem_iff","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionMeaning.full_of_accepted","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionMeaning.holds_iff_coordinates","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionMeaning.matrix_iff","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionMeaning.problem_iff_full","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionMembership.code","Concise.NativeCompanionMembership","definition"),
  ("Concise.NativeCompanionMembership.code_accepted","Concise.NativeCompanionMembership","theorem"),
  ("Concise.NativeCompanionMembership.companion_at_packet","Concise.NativeCompanionMembership","theorem"),
  ("Concise.NativeCompanionMembership.companion_at_source","Concise.NativeCompanionMembership","theorem"),
  ("Concise.NativeCompanionMembership.companion_in_history","Concise.NativeCompanionMembership","theorem"),
  ("Concise.NativeCompanionMembership.full_statement_of_member","Concise.NativeCompanionMembership","theorem"),
  ("Concise.NativeCompanionMembership.native_statement_of_member","Concise.NativeCompanionMembership","theorem"),
  ("Concise.NativeCompanionMembership.problem","Concise.NativeCompanionMembership","definition"),
  ("Concise.NativeCompanionMembership.solution_member","Concise.NativeCompanionMembership","theorem"),
  ("Concise.NativeCompanionMembership.solution_member_history","Concise.NativeCompanionMembership","theorem"),
  ("Concise.NativeCompanionMembership.solution_member_of_source","Concise.NativeCompanionMembership","theorem"),
  ("Concise.NativeUniquePairInterpretation.NativeEquations","Concise.NativeUniquePairInterpretation","definition"),
  ("Concise.NativeUniquePairInterpretation.NativeGuards","Concise.NativeUniquePairInterpretation","definition"),
  ("Concise.NativeUniquePairInterpretation.NativeMatrix","Concise.NativeUniquePairInterpretation","definition"),
  ("Concise.NativeUniquePairInterpretation.NativeProblem","Concise.NativeUniquePairInterpretation","definition"),
  ("Concise.NativeUniquePairInterpretation.ScalarPair","Concise.NativeUniquePairInterpretation","definition"),
  ("Concise.NativeUniquePairInterpretation.allNativeParameters","Concise.NativeUniquePairInterpretation","definition"),
  ("Concise.NativeUniquePairInterpretation.equations_meaning","Concise.NativeUniquePairInterpretation","theorem"),
  ("Concise.NativeUniquePairInterpretation.equations_writePair","Concise.NativeUniquePairInterpretation","theorem"),
  ("Concise.NativeUniquePairInterpretation.guards_meaning","Concise.NativeUniquePairInterpretation","theorem"),
  ("Concise.NativeUniquePairInterpretation.matrix_meaning","Concise.NativeUniquePairInterpretation","theorem"),
  ("Concise.NativeUniquePairInterpretation.parameters_meaning","Concise.NativeUniquePairInterpretation","theorem"),
  ("Concise.NativeUniquePairInterpretation.problem_meaning","Concise.NativeUniquePairInterpretation","theorem"),
  ("Concise.NativeUniquePairInterpretation.problem_packet_view","Concise.NativeUniquePairInterpretation","theorem"),
  ("Concise.NativeUniquePairInterpretation.readPair","Concise.NativeUniquePairInterpretation","definition"),
  ("Concise.NativeUniquePairInterpretation.readPair_scalarPair","Concise.NativeUniquePairInterpretation","theorem"),
  ("Concise.NativeUniquePairInterpretation.scalarPair","Concise.NativeUniquePairInterpretation","definition"),
  ("Concise.NativeUniquePairInterpretation.scalarPair_injective","Concise.NativeUniquePairInterpretation","theorem"),
  ("Concise.NativeUniquePairInterpretation.scalarPair_readPair","Concise.NativeUniquePairInterpretation","theorem"),
  ("Concise.NativeUniquePairInterpretation.scalarValues_writePair","Concise.NativeUniquePairInterpretation","theorem"),
  ("Concise.NativeUniquePairInterpretation.uniquePair_iff","Concise.NativeUniquePairInterpretation","theorem"),
  ("Concise.NativeUniquePairInterpretation.writePair","Concise.NativeUniquePairInterpretation","definition"),
  ("Concise.NativeUniquePairMembership.Member","Concise.NativeUniquePairMembership","definition"),
  ("Concise.NativeUniquePairMembership.ReproductiveProblemHolds","Concise.NativeUniquePairMembership","definition"),
  ("Concise.NativeUniquePairMembership.StoredProblemHolds","Concise.NativeUniquePairMembership","definition"),
  ("Concise.NativeUniquePairMembership.accepted_sound","Concise.NativeUniquePairMembership","theorem"),
  ("Concise.NativeUniquePairMembership.member_at","Concise.NativeUniquePairMembership","theorem"),
  ("Concise.NativeUniquePairMembership.member_exists","Concise.NativeUniquePairMembership","theorem"),
  ("Concise.NativeUniquePairMembership.member_exists_of_source","Concise.NativeUniquePairMembership","theorem"),
  ("Concise.NativeUniquePairMembership.member_four_returns","Concise.NativeUniquePairMembership","theorem"),
  ("Concise.NativeUniquePairMembership.member_history","Concise.NativeUniquePairMembership","theorem"),
  ("Concise.NativeUniquePairMembership.member_iff","Concise.NativeUniquePairMembership","theorem"),
  ("Concise.NativeUniquePairMembership.member_native","Concise.NativeUniquePairMembership","theorem"),
  ("Concise.NativeUniquePairMembership.member_sound","Concise.NativeUniquePairMembership","theorem"),
  ("Concise.NativeUniquePairMembership.member_source_sections","Concise.NativeUniquePairMembership","theorem"),
  ("Concise.NativeUniquePairMembership.stored_of_accepted","Concise.NativeUniquePairMembership","theorem"),
  ("Concise.NativeUniquePairMembership.stored_packet_iff","Concise.NativeUniquePairMembership","theorem"),
  ("Concise.NativeCompanionCore.a.eq_1","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionCore.b.eq_1","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionCore.delta.eq_1","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionCore.determinant.eq_1","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionCore.m0.eq_1","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionCore.m1.eq_1","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionCore.norm.eq_1","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionCore.orthogonal.eq_1","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionCore.problem.eq_1","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionCore.sub.eq_1","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionMeaning.CompanionRelation._proof_1","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionMeaning.CompanionRelation.eq_1","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionMeaning.CoordinateStatement.eq_1","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeCompanionMeaning.eval_problem_iff._simp_1_1","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeGeometrySemantics.ContextHolds.eq_1","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeIdealSemantics.EqHolds.eq_1","Concise.NativeCompanionMeaning","theorem"),
  ("Concise.NativeUniquePairInterpretation.allNativeParameters._sunfold","Concise.NativeUniquePairInterpretation","definition"),
  ("Concise.NativeUniquePairInterpretation.allNativeParameters._unsafe_rec","Concise.NativeUniquePairInterpretation","definition"),
  ("Concise.NativeUniquePairInterpretation.allNativeParameters.match_1","Concise.NativeUniquePairInterpretation","definition"),
  ("Concise.NativeUniquePairInterpretation.readPair.eq_1","Concise.NativeUniquePairInterpretation","theorem"),
  ("Concise.NativeUniquePairInterpretation.scalarPair._proof_1","Concise.NativeUniquePairInterpretation","theorem"),
  ("Concise.NativeUniquePairInterpretation.scalarPair.eq_1","Concise.NativeUniquePairInterpretation","theorem"),
  ("Concise.NativeUniquePairInterpretation.writePair.eq_1","Concise.NativeUniquePairInterpretation","theorem"),
  ("Concise.NativeUniquePairSemantics.evalMatrix.eq_1","Concise.NativeCompanionMeaning","theorem")
]

end CanonicalNativeAudit

open Lean Elab Command CanonicalNativeAudit in
run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Unexpected toolchain"
  let directory : System.FilePath := "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-datum-clauses/canonical-audit"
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
    if modules.contains moduleName then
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
  unless names.size == 327 && names.all (fun n => expected.any (fun row => row.1 == n.toString)) && expected.all (fun row => names.any (fun n => n.toString == row.1)) do
    throwError "Native declaration inventory differs: {names.size}"
  for n in names do
    let some idx := env.getModuleIdxFor? n | throwError "Missing expected owner {n}"
    unless expected.any (fun (name, m, k) => name == n.toString && env.header.moduleNames[idx]!.toString == m && (direct env n).kind == k) do
      throwError "Unexpected owner or kind {n}"
  unless allOwned.size == 5519 && localRows.size == 12162 do
    throwError "Global census differs: {allOwned.size}/{localRows.size}"
  let conciseModules := env.header.moduleNames.filter conciseModule
  unless conciseModules.size == 140 do throwError "Wrong source module count {conciseModules.size}"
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
  let oldFrame := (env.constants.toList.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    if env.header.moduleNames[idx]! == `Drk.Papers.NoFreeParameters.CarriedAnchorFrame && (direct env n).kind == "theorem" then some n else none).toArray.qsort Name.lt
  unless oldFrame.size == 16 do throwError "Old-frame census changed: {oldFrame.size}"
  IO.FS.writeFile (directory / "old-frame-theorems.json") (Json.pretty <| toJson (oldFrame.map Name.toString))
  let graph := buildGraph env (names ++ oldFrame)
  let memo := collectAll graph
  let mut graphRows : Array Json := #[]
  for n in graph.names do
    let node := (graph.nodes.find? n).getD ⟨#[], false, "missing"⟩
    unless node.kind != "missing" do throwError "Missing checked constant {n}"
    let info := env.checked.get.find? n
    let typeRefs := (info.map fun i => i.type.getUsedConstants).getD #[]
    let bodyRefs := ((info.bind fun i => i.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    graphRows := graphRows.push <| Json.mkObj [("name", toJson n.toString),
      ("kind", toJson node.kind), ("module",toJson ((((env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx]!).getD Name.anonymous).toString)), ("dependencies", toJson (node.dependencies.map Name.toString)),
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
    if #[`Concise.NativeIdealCore, `Concise.NativeUniquePairCore, `Concise.NativeUniquePairCodecs, `Concise.NativeCompanionCore].contains env.header.moduleNames[idx]! then
      unless builtin.isEmpty do throwError "New core axiom leak {n}: {builtin}"
    rows := rows.push <| Json.mkObj [("name", toJson n.toString),
      ("module", toJson env.header.moduleNames[idx]!.toString), ("kind", toJson (direct env n).kind),
      ("builtin_axioms", toJson (builtin.map Name.toString)),
      ("memoized_axioms", toJson (cached.map Name.toString)), ("equal", toJson true)]
    IO.FS.writeFile (directory / "owned-progress.json") (Json.arr rows).pretty
  IO.FS.writeFile (directory / "owned-axioms.json") (Json.pretty <| Json.mkObj [
    ("status", toJson "passed"), ("owned_count", toJson names.size), ("rows", Json.arr rows),
    ("full_graph_nodes", toJson graph.names.size), ("full_graph_edges", toJson graph.edgeCount),
    ("lean_version", toJson Lean.versionString), ("lean_githash", toJson Lean.githash),
    ("scope", toJson "Fresh builtin/memo equality for all327 unique owners of ten native defining-clause modules. The full140 census and local graph are fresh; old5192 builtin queries are not repeated here.")])
  logInfo m!"Fresh140-module census/local graph; all {names.size} focused builtin/memo queries passed"
