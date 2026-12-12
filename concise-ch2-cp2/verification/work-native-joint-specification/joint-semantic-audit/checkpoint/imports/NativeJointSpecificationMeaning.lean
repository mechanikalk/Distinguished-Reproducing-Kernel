import NativeJointSpecificationCertificate
import NativeJointFiniteAdjointCertificateMeaning
import NativeJointComplexRules
import NativeJointGenericSentence

/-! Full joint meaning, with the complex scalar interpretation still explicit.
Arbitrary accepted proofs and the fixed checked certificate remain separate. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace Concise.NativeJointSpecificationMeaning
open NativeJointSyntax NativeJointTypedMeaning NativeJointSpecificationCertificate
open NativeJointSentenceMeaning
universe u
variable {Scalar Index : Type u}

theorem raw_of_accepted (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops)
    (proof : P) (h : NativeJointBooleanChecker.check inferRule proof
      NativeJointSentence.sentence = true) :
    RawHolds (Index := Index) ops .nil NativeJointSentence.sentence :=
  NativeJointBooleanChecker.check_sound ops
    (NativeJointFiniteAdjointCertificateMeaning.rules_sound ops I) proof _ h

theorem generic_of_accepted (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops)
    (proof : P) (h : NativeJointBooleanChecker.check inferRule proof
      NativeJointSentence.sentence = true) :
    NativeJointGenericSentence.Sentence ops Index := by
  obtain ⟨p, hp, hv⟩ := raw_of_accepted (Index := Index) ops I proof h
  rw [NativeJointSentenceStaged.elaborates] at hp
  cases hp
  exact (NativeJointGenericSentence.eval_sentence_iff ops Index).mp hv

theorem generic (ops : ScalarOps Scalar)
    (I : NativeJointScalarReflectionSemantics.ComplexInterpretation ops) :
    NativeJointGenericSentence.Sentence ops Index :=
  generic_of_accepted ops I certificate accepted

/-- Complete source meaning of any accepted proof, including all sections. -/
theorem source_of_accepted (Index : Type u) (proof : P)
    (h : NativeJointBooleanChecker.check inferRule proof NativeJointSentence.sentence = true) :
    ∀ (compact : Bool) (s : Drk.FPL.GlobalReturnSuccessor.State compact Index),
      Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s →
        ∃! y, Drk.FPL.ReproductiveSpecificationSymmetry.Specification s y :=
  (rawHolds_sentence_iff_source Index).mp
    (raw_of_accepted complexOps NativeJointComplexRules.interpretation proof h)

/-- This instance uses the actual kernel-checked complete raw certificate. -/
theorem source (Index : Type u) :
    ∀ (compact : Bool) (s : Drk.FPL.GlobalReturnSuccessor.State compact Index),
      Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s →
        ∃! y, Drk.FPL.ReproductiveSpecificationSymmetry.Specification s y :=
  source_of_accepted Index certificate accepted

end Concise.NativeJointSpecificationMeaning
