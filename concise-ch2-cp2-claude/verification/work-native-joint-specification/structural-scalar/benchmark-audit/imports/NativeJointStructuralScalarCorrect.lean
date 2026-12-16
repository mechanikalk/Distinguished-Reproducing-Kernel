import NativeJointStructuralScalarCore
import NativeJointStructuralEqualityCorrect

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointStructuralScalarCore
open NativeJointSyntax NativeJointElaboration
open NativeJointScalarReflectionCore (ScalarTerm ArithmeticTerm Equation RuleCode selected scalar atomTerms)

theorem eraseTerm_injective (s t : TypedTerm Γ a)
    (h : eraseTerm s = eraseTerm t) : s = t := by
  have e := congrArg (elaborate Γ) h
  simp only [NativeJointStructuralEquality.elaborate_erase, Option.some.injEq] at e
  exact eq_of_heq (Sigma.mk.inj e).2

theorem typed_term_eq_decide (s t : TypedTerm Γ a) :
    NativeJointStructuralEquality.termEq (eraseTerm s) (eraseTerm t) = decide (s = t) := by
  apply Bool.eq_iff_iff.mpr
  simp only [NativeJointStructuralEquality.termEq_true_iff, decide_eq_true_eq]
  exact ⟨eraseTerm_injective s t, congrArg eraseTerm⟩

theorem atomIndex_eq (t : ScalarTerm Γ) (atoms : List (ScalarTerm Γ)) :
    atomIndex t atoms = NativeJointScalarReflectionCore.atomIndex t atoms := by
  induction atoms with
  | nil => rfl
  | cons a atoms ih =>
    simp only [atomIndex, NativeJointScalarReflectionCore.atomIndex, typed_term_eq_decide,
      decide_eq_true_eq, ih]

theorem atomTerm_eq (atoms : List (ScalarTerm Γ)) (t : TypedTerm Γ a) :
    atomTerm atoms t = NativeJointScalarReflectionCore.atomTerm atoms t := by
  simp only [atomTerm, NativeJointScalarReflectionCore.atomTerm, atomIndex_eq]

theorem reifyAux_eq (atoms : List (ScalarTerm Γ)) (t : TypedTerm Γ a) :
    reifyAux atoms t = NativeJointScalarReflectionCore.reifyAux atoms t := by
  induction t <;>
    simp_all only [reifyAux, NativeJointScalarReflectionCore.reifyAux, atomTerm_eq]

theorem reify_eq (atoms : List (ScalarTerm Γ)) (t : ScalarTerm Γ) :
    reify atoms t = NativeJointScalarReflectionCore.reify atoms t :=
  reifyAux_eq atoms t

theorem equation_eq (atoms : List (ScalarTerm Γ)) (p : TypedFormula Γ) :
    equation atoms p = NativeJointScalarReflectionCore.equation atoms p := by
  unfold equation NativeJointScalarReflectionCore.equation
  split <;> simp only [reify_eq]

theorem guardTerm_eq (atoms : List (ScalarTerm Γ)) (p : TypedFormula Γ) :
    guardTerm atoms p = NativeJointScalarReflectionCore.guardTerm atoms p := by
  unfold guardTerm NativeJointScalarReflectionCore.guardTerm
  split <;> simp only [reify_eq]

theorem inferTyped_eq (atoms : List (ScalarTerm Γ)) (Δ : List (TypedFormula Γ))
    (equationIndices guardIndices : List Nat) (proof : NativeEqualityCore.Proof)
    (s t : ScalarTerm Γ) :
    inferTyped atoms Δ equationIndices guardIndices proof s t =
      NativeJointScalarReflectionCore.inferTyped atoms Δ equationIndices guardIndices proof s t := by
  simp only [inferTyped, NativeJointScalarReflectionCore.inferTyped, reify_eq]
  have eqs : equation atoms = NativeJointScalarReflectionCore.equation atoms :=
    funext (equation_eq atoms)
  have guards : guardTerm atoms = NativeJointScalarReflectionCore.guardTerm atoms :=
    funext (guardTerm_eq atoms)
  rw [eqs, guards]

theorem inferRule_eq (Γ : List Ty) (Δ : List (TypedFormula Γ)) (code : RuleCode) :
    inferRule Γ Δ code = NativeJointScalarReflectionCore.inferRule Γ Δ code := by
  simp only [inferRule, NativeJointScalarReflectionCore.inferRule, inferTyped_eq]

end Concise.NativeJointStructuralScalarCore
