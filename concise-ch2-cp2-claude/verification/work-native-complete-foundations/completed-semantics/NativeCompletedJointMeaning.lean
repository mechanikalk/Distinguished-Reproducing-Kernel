import NativeCompletedCheckerSoundness
import NativeJointSpecificationCertificate
import NativeJointGenericSentence

/-! The unchanged full conditional joint certificate, interpreted in the actual
Cauchy quotient field using its constructed inverse. The scalar reflection
soundness is unrestricted; no guard-free scan or ComplexInterpretation is used.
The native sentence retains its own Generated and Admitted antecedents. -/
noncomputable section
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Concise.NativeCompletedJointMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointExtensible
open NativeCompletedCheckerSoundness (ops)
abbrev RuleCode := NativeJointSpecificationLiteral.RuleCode
abbrev P := Proof RuleCode
abbrev originalInfer := NativeJointSpecificationCertificate.inferRule

/-- All rules of the original finite combined calculus, over actual completed
scalar operations, with every algebraic and inverse law already proved. -/
theorem rules_sound (Index : Type) : RuleSound (Index := Index) ops originalInfer :=
  NativeCompletedCheckerSoundness.old_rules_sound Index

/-- Arbitrary-proof soundness boundary for the unchanged Boolean checker. -/
theorem raw_of_accepted (Index : Type) (proof : P) (formula : Formula)
    (ha : NativeJointBooleanChecker.check originalInfer proof formula = true) :
    RawHolds (Index := Index) ops .nil formula :=
  NativeJointBooleanChecker.check_sound ops (rules_sound Index) proof formula ha

/-- Exact generic sentence, with only actual certificate acceptance as a proof
hypothesis and no supplied scalar laws. -/
theorem generic_of_accepted (Index : Type) (proof : P)
    (ha : NativeJointBooleanChecker.check originalInfer proof NativeJointSentence.sentence = true) :
    NativeJointGenericSentence.Sentence ops Index := by
  obtain ⟨p,hp,hv⟩ := raw_of_accepted Index proof _ ha
  rw [NativeJointSentenceStaged.elaborates] at hp
  cases hp
  exact (NativeJointGenericSentence.eval_sentence_iff ops Index).mp hv

/-- The actual original accepted joint proof, using the constructed field inverse. -/
theorem joint_sentence (Index : Type) : NativeJointGenericSentence.Sentence ops Index :=
  generic_of_accepted Index NativeJointSpecificationCertificate.certificate
    NativeJointSpecificationCertificate.accepted

/-- Definitionally the operations of the completed datum, not a hypothetical
model interface. -/
theorem completed_datum_sentence (Index : Type) :
    NativeJointGenericSentence.Sentence NativeCompletedDatumBridge.scalarOps Index :=
  joint_sentence Index

end Concise.NativeCompletedJointMeaning
