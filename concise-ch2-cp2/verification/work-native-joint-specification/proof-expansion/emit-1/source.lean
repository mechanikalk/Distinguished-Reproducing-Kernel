import NativeJointSpecificationProbe
import Lean

/-! Untrusted data serialization of an existing raw certificate. The output is
plain constructor data, with no acceptance theorem and no target-specific rule.
A separate kernel check against the original sentence is mandatory. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NativeJointProofExpansion
open Concise
abbrev Rendered := String × Nat

def atom (s : String) : Rendered := (s,1)
def app (name : String) (args : List Rendered) : Rendered :=
  ("(" ++ name ++ String.join (args.map (fun r => " " ++ r.1)) ++ ")",
    1 + args.foldl (fun n r => n+r.2) 0)
def list (xs : List Rendered) : Rendered :=
  ("[" ++ String.intercalate ", " (xs.map Prod.fst) ++ "]",
    1 + xs.foldl (fun n r => n+r.2) 0)
def natural (n : Nat) : Rendered := atom (toString n)

def ty : NativeJointSyntax.Ty → Rendered
  | .scalar => atom ".scalar"
  | .boolean => atom ".boolean"
  | .index => atom ".index"
  | .prod a b => app ".prod" [ty a,ty b]
  | .arrow a b => app ".arrow" [ty a,ty b]
  | .list a => app ".list" [ty a]

def term : NativeJointSyntax.Term → Rendered
  | .bound n => app ".bound" [natural n]
  | .free n => app ".free" [natural n]
  | .zero => atom ".zero"
  | .one => atom ".one"
  | .boolean b => app ".boolean" [atom (toString b)]
  | .neg t => app ".neg" [term t]
  | .add a b => app ".add" [term a,term b]
  | .mul a b => app ".mul" [term a,term b]
  | .inv t => app ".inv" [term t]
  | .star t => app ".star" [term t]
  | .pair a b => app ".pair" [term a,term b]
  | .fst t => app ".fst" [term t]
  | .snd t => app ".snd" [term t]
  | .lam a b => app ".lam" [ty a,term b]
  | .app f t => app ".app" [term f,term t]
  | .nil a => app ".nil" [ty a]
  | .cons a b => app ".cons" [term a,term b]
  | .map a b => app ".map" [term a,term b]
  | .sum a b => app ".sum" [term a,term b]
  | .ite c a b => app ".ite" [term c,term a,term b]

def formula : NativeJointSyntax.Formula → Rendered
  | .truth => atom ".truth"
  | .falsity => atom ".falsity"
  | .eq s t => app ".eq" [term s,term t]
  | .conj p q => app ".conj" [formula p,formula q]
  | .imp p q => app ".imp" [formula p,formula q]
  | .all a p => app ".all" [ty a,formula p]
  | .ex a p => app ".ex" [ty a,formula p]

def arithmeticTerm : NativeGeometryCore.Term → Rendered
  | .var n => app ".var" [natural n]
  | .zero => atom ".zero"
  | .one => atom ".one"
  | .neg t => app ".neg" [arithmeticTerm t]
  | .add a b => app ".add" [arithmeticTerm a,arithmeticTerm b]
  | .mul a b => app ".mul" [arithmeticTerm a,arithmeticTerm b]
  | .inv t => app ".inv" [arithmeticTerm t]
  | .conj t => app ".conj" [arithmeticTerm t]

def arithmeticProof : NativeEqualityCore.Proof → Rendered
  | .premise n => app ".premise" [natural n]
  | .ideal a b ms => app ".ideal" [arithmeticTerm a,arithmeticTerm b,list (ms.map arithmeticTerm)]
  | .refl t => app ".refl" [arithmeticTerm t]
  | .symm p => app ".symm" [arithmeticProof p]
  | .trans p q => app ".trans" [arithmeticProof p,arithmeticProof q]
  | .neg p => app ".neg" [arithmeticProof p]
  | .add p q => app ".add" [arithmeticProof p,arithmeticProof q]
  | .mul p q => app ".mul" [arithmeticProof p,arithmeticProof q]
  | .inv p => app ".inv" [arithmeticProof p]
  | .conj p => app ".conj" [arithmeticProof p]

def scalarRule (r : NativeJointScalarReflectionCore.RuleCode) : Rendered :=
  app "Concise.NativeJointScalarReflectionCore.RuleCode.mk"
    [list (r.atoms.map term),list (r.equationIndices.map natural),list (r.guardIndices.map natural),
      arithmeticProof r.proof,term r.left,term r.right]

def normalizationRule : NativeJointNormalizationInference.RuleCode → Rendered
  | .termEq passes depth t => app ".termEq" [natural passes,natural depth,term t]
  | .restoreFormula passes depth p => app ".restoreFormula" [natural passes,natural depth,formula p]
  | .normalizeFormula passes depth p => app ".normalizeFormula" [natural passes,natural depth,formula p]

def computationRule : NativeJointComputationInference.RuleCode → Rendered
  | .mapNil a body => app ".mapNil" [ty a,term body]
  | .mapCons a body head tail => app ".mapCons" [ty a,term body,term head,term tail]
  | .sumNil a body => app ".sumNil" [ty a,term body]
  | .sumCons a body head tail => app ".sumCons" [ty a,term body,term head,term tail]
  | .iteTrue s t => app ".iteTrue" [term s,term t]
  | .iteFalse s t => app ".iteFalse" [term s,term t]
  | .booleanCases p => app ".booleanCases" [formula p]
  | .listInduction a p => app ".listInduction" [ty a,formula p]

def finiteRule : NativeJointFiniteInference.RuleCode → Rendered
  | .sumCongruence a xs left right => app ".sumCongruence" [ty a,term xs,term left,term right]
  | .sumMap a xs body result => app ".sumMap" [ty a,term xs,term body,term result]

def rule : NativeJointFiniteAdjointCertificate.RuleCode → Rendered
  | .inl (.inl r) => app ".inl" [app ".inl" [scalarRule r]]
  | .inl (.inr (.inl r)) => app ".inl" [app ".inr" [app ".inl" [normalizationRule r]]]
  | .inl (.inr (.inr r)) => app ".inl" [app ".inr" [app ".inr" [computationRule r]]]
  | .inr r => app ".inr" [finiteRule r]

def proof (renderRule : RuleCode → Rendered) : NativeJointExtensible.Proof RuleCode → Rendered
  | .hyp n => app ".hyp" [natural n]
  | .truth => atom ".truth"
  | .absurd p => app ".absurd" [proof renderRule p]
  | .conjIntro p q => app ".conjIntro" [proof renderRule p,proof renderRule q]
  | .conjLeft q p => app ".conjLeft" [formula q,proof renderRule p]
  | .conjRight q p => app ".conjRight" [formula q,proof renderRule p]
  | .impIntro p => app ".impIntro" [proof renderRule p]
  | .impElim q p r => app ".impElim" [formula q,proof renderRule p,proof renderRule r]
  | .allIntro p => app ".allIntro" [proof renderRule p]
  | .allElim a q t p => app ".allElim" [ty a,formula q,term t,proof renderRule p]
  | .exIntro t p => app ".exIntro" [term t,proof renderRule p]
  | .exElim a q p r => app ".exElim" [ty a,formula q,proof renderRule p,proof renderRule r]
  | .eqRefl => atom ".eqRefl"
  | .eqSymm p => app ".eqSymm" [proof renderRule p]
  | .eqTrans t p q => app ".eqTrans" [term t,proof renderRule p,proof renderRule q]
  | .eqSubst a q s t p r => app ".eqSubst" [ty a,formula q,term s,term t,proof renderRule p,proof renderRule r]
  | .beta => atom ".beta"
  | .fstPair => atom ".fstPair"
  | .sndPair => atom ".sndPair"
  | .prodExt p q => app ".prodExt" [proof renderRule p,proof renderRule q]
  | .funExt p => app ".funExt" [proof renderRule p]
  | .rule r => app ".rule" [renderRule r]

#eval do
  let rendered := proof rule Concise.NativeJointSpecificationCertificate.certificate
  let header := "import NativeJointCombinedCore\nimport NativeJointFiniteInference\n\n/-! Untrusted generated literal data. Acceptance must be checked separately against the original joint sentence. -/\nset_option genInjectivity false\nset_option backward.match.sparseCases false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace Concise.NativeJointSpecificationLiteral\nabbrev RuleCode := Sum NativeJointCombinedCore.RuleCode NativeJointFiniteInference.RuleCode\nabbrev P := NativeJointExtensible.Proof RuleCode\ndef certificate : P :=\n"
  let source := header ++ rendered.1 ++ "\nend Concise.NativeJointSpecificationLiteral\n"
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-specification/proof-expansion/NativeJointSpecificationLiteral.lean" source
  let report := Lean.Json.mkObj [
    ("scope",Lean.toJson "Untrusted constructor serialization; no acceptance theorem or equality-to-builder theorem is asserted."),
    ("rendered_ast_nodes_including_payloads",Lean.toJson rendered.2),
    ("literal_expression_bytes",Lean.toJson rendered.1.utf8ByteSize),
    ("source_bytes",Lean.toJson source.utf8ByteSize),
    ("target_for_independent_check",Lean.toJson "Concise.NativeJointSentence.sentence")]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-specification/proof-expansion/emission.json" report.pretty
end NativeJointProofExpansion
