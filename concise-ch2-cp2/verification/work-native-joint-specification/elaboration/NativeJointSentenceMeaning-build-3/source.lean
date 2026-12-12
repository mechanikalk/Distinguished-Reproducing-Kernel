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
  ⟨if face then ((1 + h) * (1 + h)) * (1 + h)
    else (((1 + -h) * (1 + -h)) * (1 + -h))⁻¹⟩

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

end Concise.NativeJointSentenceMeaning
