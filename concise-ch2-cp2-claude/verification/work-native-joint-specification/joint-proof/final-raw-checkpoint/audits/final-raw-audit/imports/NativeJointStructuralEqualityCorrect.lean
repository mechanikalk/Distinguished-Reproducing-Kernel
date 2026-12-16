import NativeJointStructuralEquality

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointStructuralEquality
open NativeJointSyntax NativeJointElaboration

 theorem lookupVar_index (v : Var Γ a) : lookupVar Γ v.index = some ⟨a,v⟩ := by
  induction v with
  | zero => rfl
  | succ v ih => simp [Var.index, lookupVar, ih]

 theorem elaborate_erase (t : TypedTerm Γ a) :
    elaborate Γ (eraseTerm t) = some ⟨a,t⟩ := by
  induction t <;> simp_all [eraseTerm, elaborate, expect, lookupVar_index]

 theorem elaborateFormula_erase (p : TypedFormula Γ) :
    elaborateFormula Γ (eraseFormula p) = some p := by
  induction p <;> simp_all [eraseFormula, elaborateFormula, elaborate_erase, expect]

 theorem eraseFormula_injective (p q : TypedFormula Γ)
    (h : eraseFormula p = eraseFormula q) : p = q := by
  have e := congrArg (elaborateFormula Γ) h
  simpa only [elaborateFormula_erase, Option.some.injEq] using e

 theorem termEq_true_iff (a b : Term) : termEq a b = true ↔ a = b := by
  induction a generalizing b <;> cases b <;> simp_all [termEq]
  all_goals constructor <;> intro h <;> cases h <;> simp_all

 theorem formulaEq_true_iff (p q : Formula) : formulaEq p q = true ↔ p = q := by
  induction p generalizing q <;> cases q <;> simp_all [formulaEq, termEq_true_iff]
  all_goals constructor <;> intro h <;> cases h <;> simp_all

 theorem typedFormulaEq_true_iff (p q : TypedFormula Γ) :
    typedFormulaEq p q = true ↔ p = q := by
  rw [typedFormulaEq, formulaEq_true_iff]
  constructor
  · exact eraseFormula_injective p q
  · intro h; cases h; rfl

 theorem typedFormulaEq_eq_decide (p q : TypedFormula Γ) :
    typedFormulaEq p q = decide (p = q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [typedFormulaEq_true_iff, decide_eq_true_eq]

end Concise.NativeJointStructuralEquality
