import NativeJointSentenceMeaning
import NativeJointSentenceStaged

/-! Kernel-checked reduction of the exact closed AST through the generic
elaborator and evaluator. Staging only caches syntax, and asserts no truth. -/
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace Concise.NativeJointSentenceMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
universe u

theorem sentenceMeaning_literal (Index : Type u) :
    sentenceMeaning Index ↔ LiteralSentence Index := by
  have hc : ofWellFormed [] NativeJointSentence.sentence NativeJointSentence.sentence_well_formed =
      NativeJointSentenceStaged.sentence := by
    simp only [ofWellFormed, NativeJointSentenceStaged.elaborates, Option.get_some]
  unfold sentenceMeaning interpretFormula
  rw [hc]
  simp only [NativeJointSentenceStaged.sentence, evalFormula, evalTerm, Env.get,
    complexOps, LiteralSentence, LiteralRelation, LiteralGenerated, LiteralAdmitted,
    LiteralCompanion, LiteralOutputFields, literalKernel, literalRows,
    literalReturn, literalMovedRows, ExistsUnique]

end Concise.NativeJointSentenceMeaning
