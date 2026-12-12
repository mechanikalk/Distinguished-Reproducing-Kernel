import NativeJointSentenceMeaning
import NativeJointGenericSentence

/-! The generic syntactic reduction is specialized to explicit complex
operations only after the evaluator has been eliminated. -/
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
namespace Concise.NativeJointSentenceMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
universe u

@[simp] theorem generic_kernel {Index : Type u} (face : Bool) :
    NativeJointGenericSentence.kernel (Index := Index) complexOps face = literalKernel (Index := Index) face := by
  funext z w
  cases face <;> rfl

@[simp] theorem generic_return {Index : Type u} (a b z : LiftedPoint Index) :
    NativeJointGenericSentence.applyReturn complexOps a b z = literalReturn a b z := rfl

@[simp] theorem generic_rows {Index : Type u} (face : Bool) (rows : List (LiftedRow Index)) :
    NativeJointGenericSentence.rowsSection complexOps face rows = literalRows face rows := by
  unfold NativeJointGenericSentence.rowsSection
  rw [generic_kernel]
  rfl

@[simp] theorem generic_movedRows {Index : Type u} (face : Bool)
    (a b : LiftedPoint Index) (rows : List (LiftedRow Index)) :
    NativeJointGenericSentence.movedRowsSection complexOps face a b rows = literalMovedRows face a b rows := by
  unfold NativeJointGenericSentence.movedRowsSection
  simp only [generic_kernel, generic_return]
  rfl

@[simp] theorem generic_generated {Index : Type u} (face : Bool) (s : LiftedState Index) :
    NativeJointGenericSentence.Generated complexOps face s ↔ LiteralGenerated face s := by
  simp only [NativeJointGenericSentence.Generated, LiteralGenerated, generic_rows]

@[simp] theorem generic_admitted {Index : Type u} (face : Bool) (s : LiftedState Index) :
    NativeJointGenericSentence.Admitted complexOps face s ↔ LiteralAdmitted face s := by
  unfold NativeJointGenericSentence.Admitted
  rw [generic_kernel]
  rfl

@[simp] theorem generic_companion {Index : Type u} (s : LiftedState Index) (v : LiftedPoint Index) :
    NativeJointGenericSentence.Companion complexOps s v ↔ LiteralCompanion s v := by rfl

@[simp] theorem generic_fields {Index : Type u} (face : Bool) (s : LiftedState Index)
    (y : LiftedOutput Index) (v : LiftedPoint Index) :
    NativeJointGenericSentence.Fields complexOps face s y v ↔ LiteralOutputFields face s y v := by
  simp only [NativeJointGenericSentence.Fields, LiteralOutputFields, generic_return, generic_rows, generic_movedRows]

@[simp] theorem generic_relation {Index : Type u} (face : Bool) (s : LiftedState Index) (y : LiftedOutput Index) :
    NativeJointGenericSentence.Relation complexOps face s y ↔ LiteralRelation face s y := by
  simp only [NativeJointGenericSentence.Relation, LiteralRelation, generic_generated,
    generic_admitted, generic_companion, generic_fields]

@[simp] theorem generic_sentence (Index : Type u) :
    NativeJointGenericSentence.Sentence complexOps Index ↔ LiteralSentence Index := by
  simp only [NativeJointGenericSentence.Sentence, LiteralSentence, ExistsUnique,
    generic_generated, generic_admitted, generic_relation]

/-- The actual closed AST is elaborated and interpreted by the generic layer. -/
theorem sentenceMeaning_literal (Index : Type u) :
    sentenceMeaning Index ↔ LiteralSentence Index := by
  have hc : ofWellFormed [] NativeJointSentence.sentence NativeJointSentence.sentence_well_formed =
      NativeJointSentenceStaged.sentence := by
    simp only [ofWellFormed, NativeJointSentenceStaged.elaborates, Option.get_some]
  unfold sentenceMeaning interpretFormula
  rw [hc]
  exact (NativeJointGenericSentence.eval_sentence_iff complexOps Index).trans (generic_sentence Index)

end Concise.NativeJointSentenceMeaning
