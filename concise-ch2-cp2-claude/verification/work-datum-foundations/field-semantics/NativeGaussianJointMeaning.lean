import NativeGaussianGuardFreeMeaning
import NativeScalarJointGuardFree
import NativeJointSpecificationCertificate
import NativeJointGenericSentence

/-! The unchanged full native conditional certificate interpreted over explicit
Gaussian rational operations. The field specialization below uses the actual
constructed inverse. This is a model, not full complex-carrier reconstruction. -/
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeGaussianJointMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointExtensible
open NativeGaussianReflectionMeaning NativeScalarJointGuardFree
abbrev RuleCode := NativeJointSpecificationLiteral.RuleCode
abbrev P := Proof RuleCode
abbrev originalInfer := NativeJointSpecificationCertificate.inferRule

def guardFreeInfer : RuleInference RuleCode :=
  NativeJointRuleUnion.infer
    (NativeJointRuleUnion.infer NativeGaussianGuardFreeMeaning.inferGuardFree
      (NativeJointRuleUnion.infer NativeJointNormalizationInference.inferRule NativeJointComputationInference.inferRule))
    NativeJointFiniteInference.inferRule

/-- The restriction agrees with the unchanged inference function on every rule
payload permitted by the syntactic guard-free property. -/
theorem infer_agrees (Γ : List Ty) (Δ : List (TypedFormula Γ)) (code : RuleCode)
    (h : codeGuardFree code = true) : originalInfer Γ Δ code = guardFreeInfer Γ Δ code := by
  cases code with
  | inr finite => rfl
  | inl combined =>
    cases combined with
    | inr other => rfl
    | inl scalar =>
      have hg : scalar.guardIndices = [] := of_decide_eq_true h
      simp only [originalInfer,NativeJointCombinedCore.inferRule,guardFreeInfer,
        NativeJointRuleUnion.infer,NativeGaussianGuardFreeMeaning.inferGuardFree,hg,ite_true]

universe u
variable (inverse : NativeGaussianRational.Scalar → NativeGaussianRational.Scalar)
local notation "O" => operatorOps inverse

theorem rules_sound (Index : Type) : RuleSound (Index := Index) O guardFreeInfer :=
  NativeJointRuleUnion.sound O _ _
    (NativeJointRuleUnion.sound O _ _
      (NativeGaussianGuardFreeMeaning.inferGuardFree_sound inverse)
      (NativeJointRuleUnion.sound O _ _
        (NativeJointNormalizationInference.inferRule_sound O)
        (NativeJointComputationInference.inferRule_sound O)))
    (NativeJointFiniteInference.inferRule_sound O)

/-- Arbitrary-proof boundary; the old checker and syntactic rule restriction
are the only proof hypotheses. No fixed certificate is used by this theorem. -/
theorem raw_of_guard_free_accepted (Index : Type) (proof : P) (formula : Formula)
    (hf : NativeScalarProofRestriction.allRules codeGuardFree proof = true)
    (ha : NativeJointBooleanChecker.check originalInfer proof formula = true) :
    RawHolds (Index := Index) O .nil formula := by
  have he := NativeScalarProofRestriction.check_eq codeGuardFree originalInfer guardFreeInfer
    infer_agrees proof formula hf
  exact NativeJointBooleanChecker.check_sound O (rules_sound inverse Index) proof formula (he ▸ ha)

theorem generic_of_guard_free_accepted (Index : Type) (proof : P)
    (hf : NativeScalarProofRestriction.allRules codeGuardFree proof = true)
    (ha : NativeJointBooleanChecker.check originalInfer proof NativeJointSentence.sentence = true) :
    NativeJointGenericSentence.Sentence O Index := by
  obtain ⟨p,hp,hv⟩ := raw_of_guard_free_accepted inverse Index proof _ hf ha
  rw [NativeJointSentenceStaged.elaborates] at hp
  cases hp
  exact (NativeJointGenericSentence.eval_sentence_iff O Index).mp hv

/-- Actual unchanged full joint proof, not merely a package containing a target theorem. -/
theorem joint_sentence (Index : Type) : NativeJointGenericSentence.Sentence O Index :=
  generic_of_guard_free_accepted inverse Index NativeJointSpecificationCertificate.certificate
    certificate_guard_free NativeJointSpecificationCertificate.accepted

/-- Full conditional native sentence with the constructed genuine inverse. -/
theorem field_joint_sentence (Index : Type) :
    NativeJointGenericSentence.Sentence (operatorOps NativeGaussianRational.inv) Index :=
  joint_sentence NativeGaussianRational.inv Index

end Concise.NativeGaussianJointMeaning
