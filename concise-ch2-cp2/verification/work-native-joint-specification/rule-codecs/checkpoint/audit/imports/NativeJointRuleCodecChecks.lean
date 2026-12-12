import NativeJointRuleCodecs

/-! Kernel-checked numeral boundaries use the unconditional codec roundtrips;
large numeral payloads are not expanded as a runtime benchmark. Raw inference
still checks the actual decoded proof and requested formula. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointRuleCodecChecks
open NativeJointSyntax NativeJointExtensible NativeJointExtendedCodecs NativeJointRuleCodecs
open NativeJointCodecs (encodeFormula)

theorem encode_injective (c : RuleCodec A) {x y : A} (h : c.encode x = c.encode y) : x = y := by
  have hd := congrArg c.decode h
  rw [c.decode_encode, c.decode_encode] at hd
  exact Option.some.inj hd

def scalarPayload : NativeJointScalarReflectionCore.RuleCode :=
  ⟨[.bound 17,.free 42], [0,5,11], [7,23],
    .ideal (.var 3) (.var 8) [.var 100,.conj (.var 21)], .add .one (.bound 17), .free 42⟩
theorem all_scalar_fields_roundtrip :
    scalarCodec.decode (scalarCodec.encode scalarPayload) = some scalarPayload :=
  scalarCodec.decode_encode scalarPayload

def scalarProof : Proof NativeJointCombinedCore.RuleCode :=
  .rule (.inl ⟨[],[],[],.ideal .zero .zero [],.zero,.zero⟩)
theorem encoded_scalar_check :
    rawCheck combinedCodec NativeJointCombinedCore.inferRule
      (encodeProof combinedCodec scalarProof) (encodeFormula (.eq .zero .zero)) = true := by
  rw [rawCheck_encode]
  decide

theorem encoded_scalar_wrong_target_rejected :
    rawCheck combinedCodec NativeJointCombinedCore.inferRule
      (encodeProof combinedCodec scalarProof) (encodeFormula (.eq .zero .one)) = false := by
  rw [rawCheck_encode]
  decide

def normalizationProof : Proof NativeJointCombinedCore.RuleCode :=
  .rule (.inr (.inl (.termEq 2 8 (.fst (.pair .one .zero)))))
theorem encoded_normalization_check :
    rawCheck combinedCodec NativeJointCombinedCore.inferRule
      (encodeProof combinedCodec normalizationProof)
      (encodeFormula (.eq (.fst (.pair .one .zero)) .one)) = true := by
  rw [rawCheck_encode]
  decide

def computationProof : Proof NativeJointCombinedCore.RuleCode :=
  .rule (.inr (.inr (.iteFalse .one .zero)))
theorem encoded_computation_check :
    rawCheck combinedCodec NativeJointCombinedCore.inferRule
      (encodeProof combinedCodec computationProof)
      (encodeFormula (.eq (.ite (.boolean false) .one .zero) .zero)) = true := by
  rw [rawCheck_encode]
  decide

abbrev FiniteCode := Sum NativeJointCombinedCore.RuleCode NativeJointFiniteInference.RuleCode
def finiteInfer : RuleInference FiniteCode :=
  NativeJointRuleUnion.infer NativeJointCombinedCore.inferRule NativeJointFiniteInference.inferRule
def sumEquality : Formula := .eq (.sum (.nil .scalar) (.bound 0)) (.sum (.nil .scalar) (.bound 0))
def rowPremise : Formula := .all .scalar (.eq (.bound 0) (.bound 0))
def finiteLeaf : Proof FiniteCode := .rule (.inr (.sumCongruence .scalar (.nil .scalar) (.bound 0) (.bound 0)))
def finiteProof : Proof FiniteCode := .impElim rowPremise finiteLeaf (.allIntro .eqRefl)
theorem encoded_finite_check :
    rawCheck finiteCombinedCodec finiteInfer (encodeProof finiteCombinedCodec finiteProof)
      (encodeFormula sumEquality) = true := by
  rw [rawCheck_encode]
  decide

theorem encoded_finite_missing_premise_rejected :
    rawCheck finiteCombinedCodec finiteInfer (encodeProof finiteCombinedCodec finiteLeaf)
      (encodeFormula sumEquality) = false := by
  rw [rawCheck_encode]
  decide

theorem malformed_proof_rejected :
    rawCheck finiteCombinedCodec finiteInfer 0 (encodeFormula .truth) = false := by rfl

theorem malformed_sum_tag_rejected :
    (tokenSum NativeUniquePairCodecs.Tokens.index NativeUniquePairCodecs.Tokens.index).parse [2] = none := by rfl

theorem whole_extended_proof_roundtrip (p : Proof FiniteCode) :
    decodeProof finiteCombinedCodec (encodeProof finiteCombinedCodec p) = some p :=
  decodeProof_encode finiteCombinedCodec p

theorem whole_extended_proof_injective {p q : Proof FiniteCode}
    (h : encodeProof finiteCombinedCodec p = encodeProof finiteCombinedCodec q) : p = q :=
  encodeProof_injective finiteCombinedCodec h

#print axioms encoded_scalar_check
#print axioms encoded_normalization_check
#print axioms encoded_computation_check
#print axioms encoded_finite_check
#print axioms whole_extended_proof_roundtrip
#print axioms whole_extended_proof_injective
end Concise.NativeJointRuleCodecChecks
