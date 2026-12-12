import NativeJointSentenceReduction
import NativeJointSentenceEquivalence

/-! Exact descriptive adequacy of the literal joint sentence. This equivalence
is not a checked proof of the sentence and introduces no geometric opcode. -/
noncomputable section
namespace Concise.NativeJointSentenceMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
universe u

/-- Whole sections, every expansion, one shared companion, and unique whole output. -/
theorem sentenceMeaning_iff_source (Index : Type u) : sentenceMeaning Index ↔
    ∀ (compact : Bool) (s : Drk.FPL.GlobalReturnSuccessor.State compact Index),
      Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s →
        ∃! y, Drk.FPL.ReproductiveSpecificationSymmetry.Specification s y := by
  exact (sentenceMeaning_literal Index).trans
    ((literalSentence_iff Index).trans (NativeJointRelationModel.sentence_iff Index))

/-- The same equivalence for the generic checker's raw interpretation API. -/
theorem rawHolds_sentence_iff_source (Index : Type u) :
    RawHolds (Index := Index) complexOps .nil NativeJointSentence.sentence ↔
      ∀ (compact : Bool) (s : Drk.FPL.GlobalReturnSuccessor.State compact Index),
        Drk.FPL.IntrinsicPhaseSuccessor.GluedAdmitted compact Index s →
          ∃! y, Drk.FPL.ReproductiveSpecificationSymmetry.Specification s y := by
  exact (rawHolds_iff_interpret complexOps .nil NativeJointSentence.sentence
    NativeJointSentence.sentence_well_formed).trans (sentenceMeaning_iff_source Index)

end Concise.NativeJointSentenceMeaning
