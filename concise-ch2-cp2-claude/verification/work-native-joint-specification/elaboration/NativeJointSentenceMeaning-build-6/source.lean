import NativeJointCheckedMeaning
import NativeJointSentence
import NativeJointRelationModel
import Mathlib.Logic.Equiv.List

/-! Interpretation of the literal joint AST in the ordinary complex model.
The generic evaluator and raw sentence remain unchanged. -/
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeJointSentenceMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativeSectionRows NativeJointSourceModel
universe u

abbrev LiftedScalar := ULift.{u} ℂ
abbrev LiftedPoint (Index : Type u) := Carrier LiftedScalar.{u} Index NativeJointSentence.pointTy
abbrev LiftedRow (Index : Type u) := Carrier LiftedScalar.{u} Index NativeJointSentence.rowTy
abbrev LiftedSection (Index : Type u) := Carrier LiftedScalar.{u} Index NativeJointSentence.sectionTy
abbrev LiftedKernel (Index : Type u) := Carrier LiftedScalar.{u} Index NativeJointSentence.kernelTy
abbrev LiftedState (Index : Type u) := Carrier LiftedScalar.{u} Index NativeJointSentence.stateTy
abbrev LiftedOutput (Index : Type u) := Carrier LiftedScalar.{u} Index NativeJointSentence.outputTy

def complexOps : ScalarOps LiftedScalar.{u} where
  zero := ⟨0⟩
  one := ⟨1⟩
  neg z := ⟨-z.down⟩
  add z w := ⟨z.down + w.down⟩
  mul z w := ⟨z.down * w.down⟩
  inv z := ⟨z.down⁻¹⟩
  star z := ⟨star z.down⟩

def pointEquiv (Index : Type u) : LiftedPoint Index ≃ Point :=
  Equiv.prodCongr Equiv.ulift Equiv.ulift

def rowEquiv (Index : Type u) : LiftedRow Index ≃ Row :=
  Equiv.prodCongr Equiv.ulift (pointEquiv Index)

def rowsEquiv (Index : Type u) : List (LiftedRow Index) ≃ List Row :=
  Equiv.listEquivOfEquiv (rowEquiv Index)

def sectionEquiv (Index : Type u) : LiftedSection Index ≃ RawSection :=
  Equiv.arrowCongr (pointEquiv Index) Equiv.ulift

def kernelEquiv (Index : Type u) : LiftedKernel Index ≃ RawKernel :=
  Equiv.arrowCongr (pointEquiv Index) (sectionEquiv Index)

def stateEquiv (Index : Type u) : LiftedState Index ≃ RawState Index :=
  Equiv.prodCongr (kernelEquiv Index)
    (Equiv.prodCongr Equiv.ulift (Equiv.prodCongr (pointEquiv Index)
      (Equiv.arrowCongr (Equiv.refl Index) (sectionEquiv Index))))

def outputEquiv (Index : Type u) : LiftedOutput Index ≃ RawOutput Index :=
  Equiv.prodCongr (kernelEquiv Index) (stateEquiv Index)

/-- Exactly the multiplication tree in the raw cubic, with total inversion. -/
def literalKernel {Index : Type u} (face : Bool) (z w : LiftedPoint Index) : LiftedScalar.{u} :=
  let h := z.1.down * star w.1.down + z.2.down * star w.2.down
  if face then ⟨((1 + h) * (1 + h)) * (1 + h)⟩
    else ⟨(((1 + -h) * (1 + -h)) * (1 + -h))⁻¹⟩

def literalRows {Index : Type u} (face : Bool) (rows : List (LiftedRow Index)) : LiftedSection Index :=
  fun z => rows.foldr (fun row acc =>
    ⟨row.1.down * (literalKernel face z row.2).down + acc.down⟩) ⟨0⟩

def GeneratedFormula : Formula :=
  NativeJointSentence.generated (.bound 1) (.bound 0)

theorem generated_formed :
    wellFormed [NativeJointSentence.stateTy, .boolean] GeneratedFormula = true := by decide

def generatedMeaning {Index : Type u} (face : Bool) (s : LiftedState Index) : Prop :=
  interpretFormula complexOps
    (show Env LiftedScalar.{u} Index [NativeJointSentence.stateTy, .boolean] from
      .cons s (.cons (ULift.up face) .nil)) GeneratedFormula generated_formed

/-- Definitional reduction of the actual raw AST through the generic elaborator. -/
theorem generatedMeaning_literal {Index : Type u} (face : Bool) (s : LiftedState Index) :
    generatedMeaning face s ↔ ∀ i, ∃ rows : List (LiftedRow Index),
      s.2.2.2 i = literalRows face rows := by
  cases face <;> rfl

def literalReturn {Index : Type u} (u v z : LiftedPoint Index) : LiftedPoint Index :=
  let a := u.1.down * star v.1.down + -(v.1.down * star u.1.down)
  let b := u.1.down * star v.2.down + -(v.1.down * star u.2.down)
  let c := u.2.down * star v.1.down + -(v.2.down * star u.1.down)
  let d := u.2.down * star v.2.down + -(v.2.down * star u.2.down)
  (⟨(a + (a + d)) * z.1.down + b * z.2.down⟩,
    ⟨c * z.1.down + (d + (a + d)) * z.2.down⟩)

def literalMovedRows {Index : Type u} (face : Bool) (u v : LiftedPoint Index)
    (rows : List (LiftedRow Index)) : LiftedSection Index :=
  fun z => rows.foldr (fun row acc =>
    ⟨row.1.down * (literalKernel face z (literalReturn u v row.2)).down + acc.down⟩) ⟨0⟩

def LiteralGenerated {Index : Type u} (face : Bool) (s : LiftedState Index) : Prop :=
  ∀ i, ∃ rows, s.2.2.2 i = literalRows face rows

def LiteralAdmitted {Index : Type u} (face : Bool) (s : LiftedState Index) : Prop :=
  s.1 = literalKernel face ∧
  (⟨star s.2.1.down * s.2.1.down⟩ : LiftedScalar.{u}) = ⟨1⟩ ∧
  (⟨star s.2.2.1.1.down * s.2.2.1.1.down + star s.2.2.1.2.down * s.2.2.1.2.down⟩ : LiftedScalar.{u}) = ⟨1⟩

def LiteralCompanion {Index : Type u} (s : LiftedState Index) (v : LiftedPoint Index) : Prop :=
  (⟨star s.2.2.1.1.down * v.1.down + star s.2.2.1.2.down * v.2.down⟩ : LiftedScalar.{u}) = ⟨0⟩ ∧
  (⟨s.2.2.1.1.down * v.2.down + -(s.2.2.1.2.down * v.1.down)⟩ : LiftedScalar.{u}) = s.2.1

def LiteralOutputFields {Index : Type u} (face : Bool) (s : LiftedState Index)
    (y : LiftedOutput Index) (v : LiftedPoint Index) : Prop :=
  y.1 = (fun z w => s.1 (literalReturn s.2.2.1 v z) (literalReturn s.2.2.1 v w)) ∧
  y.2.1 = y.1 ∧ y.2.2.1 = s.2.1 ∧
  y.2.2.2.1 = literalReturn s.2.2.1 v s.2.2.1 ∧
  ∀ i rows, s.2.2.2 i = literalRows face rows →
    y.2.2.2.2 i = literalMovedRows face s.2.2.1 v rows

def LiteralRelation {Index : Type u} (face : Bool) (s : LiftedState Index)
    (y : LiftedOutput Index) : Prop :=
  LiteralGenerated face y.2 ∧ LiteralAdmitted face s ∧
    ∃ v, LiteralCompanion s v ∧ LiteralOutputFields face s y v

def LiteralSentence (Index : Type u) : Prop :=
  ∀ (face : ULift.{u} Bool) (s : LiftedState Index),
    LiteralGenerated face.down s ∧ LiteralAdmitted face.down s →
      ∃! y, LiteralRelation face.down s y

def sentenceMeaning (Index : Type u) : Prop :=
  interpretFormula (Index := Index) complexOps .nil
    NativeJointSentence.sentence NativeJointSentence.sentence_well_formed

def checkedSentence : TypedFormula [] :=
  (elaborateFormula [] NativeJointSentence.sentence).getD .falsity

theorem checkedSentence_compilation :
    elaborateFormula [] NativeJointSentence.sentence = some checkedSentence := by decide

/-- This is a reduction of the actual checked AST, not an alternative sentence. -/
theorem sentenceMeaning_literal (Index : Type u) :
    sentenceMeaning Index ↔ LiteralSentence Index := by
  trace "begin whole sentence proof"
  have hc : ofWellFormed [] NativeJointSentence.sentence NativeJointSentence.sentence_well_formed = checkedSentence := by
    simp only [ofWellFormed, checkedSentence_compilation, Option.get_some]
  trace "checked elaboration linked"
  unfold sentenceMeaning interpretFormula
  rw [hc]
  trace "interpretation rewritten"
  constructor
  · intro h face s hs
    have hs' := h face s ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
    obtain ⟨y, ⟨hyg, hsa, v, hv, hk, hki, hp, hd, hc⟩, hu⟩ := hs'
    refine ⟨y, ⟨hyg, hsa, v, hv, hk, hki, hp, hd, hc⟩, ?_⟩
    intro z hz
    obtain ⟨hzg, hza, w, hw, hzk, hzki, hzp, hzd, hzc⟩ := hz
    exact hu z ⟨hzg, hza, w, hw, hzk, hzki, hzp, hzd, hzc⟩
  · intro h face s hs
    have hs' := h face s ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩
    obtain ⟨y, ⟨hyg, hsa, v, hv, hk, hki, hp, hd, hc⟩, hu⟩ := hs'
    refine ⟨y, ⟨hyg, hsa, v, hv, hk, hki, hp, hd, hc⟩, ?_⟩
    intro z hz
    obtain ⟨hzg, hza, w, hw, hzk, hzki, hzp, hzd, hzc⟩ := hz
    exact hu z ⟨hzg, hza, w, hw, hzk, hzki, hzp, hzd, hzc⟩

end Concise.NativeJointSentenceMeaning
