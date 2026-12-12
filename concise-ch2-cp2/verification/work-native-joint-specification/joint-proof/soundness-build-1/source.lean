import NativeJointBooleanCheckerSoundness
import NativeJointFiniteAdjointCertificateMeaning
import NativeJointComplexRules
import NativeJointGenericSentence

/-! Full joint meaning, with the complex scalar interpretation still explicit.
This module supplies only the arbitrary accepted-proof boundary. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace Concise.NativeJointSpecificationSoundness
open NativeJointSyntax NativeJointTypedMeaning
abbrev P := NativeJointFiniteAdjointCertificate.P
abbrev inferRule := NativeJointFiniteAdjointCertificate.inferRule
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

/-- Complete source meaning of any accepted proof, including all sections. -/
theorem source_of_accepted (Index : Type u) (proof : P)
    (h : NativeJointBooleanChecker.check inferRule proof NativeJointSentence.sentence = true) :
    ∀ (compact : Bool) (s : Drk.FPL.GlobalReturnSuccessor.State compact Index),
      Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s →
        ∃! y, Drk.FPL.ReproductiveSpecificationSymmetry.Specification s y :=
  (rawHolds_sentence_iff_source Index).mp
    (raw_of_accepted complexOps NativeJointComplexRules.interpretation proof h)


end Concise.NativeJointSpecificationSoundness
