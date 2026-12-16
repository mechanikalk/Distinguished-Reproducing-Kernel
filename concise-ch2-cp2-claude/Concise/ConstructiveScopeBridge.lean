import Concise.ConstructiveScope
import Drk.Papers.Logicality.TraceFormulaDerivations

/-! Exact old/new scope correspondence. These theorem statements intentionally
mention inherited Finset scope and therefore retain its implementation axioms.
They neither replace numeric proof checking nor remove bounded-row semantic DNE. -/
namespace Concise.ConstructiveScope
open Drk.Logicality.NativeArithmetic

theorem term_mem_legacy (i : Nat) (a : ATerm) :
    i ∈ termRegisters a ↔ i ∈ Drk.Logicality.NativeArithmetic.termRegisters a := by
  induction a with
  | lit n => simp only [termRegisters, Drk.Logicality.NativeArithmetic.termRegisters,
      List.not_mem_nil, Finset.notMem_empty]
  | ref j => simp only [termRegisters, Drk.Logicality.NativeArithmetic.termRegisters,
      List.mem_singleton, Finset.mem_singleton]
  | plus a b ha hb | times a b ha hb =>
    simp only [termRegisters, Drk.Logicality.NativeArithmetic.termRegisters,
      List.mem_append, Finset.mem_union, ha, hb]

theorem formula_mem_legacy (i : Nat) (φ : NFormula) :
    i ∈ formulaRegisters φ ↔ i ∈ Drk.Logicality.NativeArithmetic.formulaRegisters φ := by
  induction φ with
  | equal a b =>
    simp only [formulaRegisters, Drk.Logicality.NativeArithmetic.formulaRegisters,
      List.mem_append, Finset.mem_union, term_mem_legacy]
  | conj a b ha hb | disj a b ha hb =>
    simp only [formulaRegisters, Drk.Logicality.NativeArithmetic.formulaRegisters,
      List.mem_append, Finset.mem_union, ha, hb]
  | neg a ha => exact ha
  | existsReg j body ih =>
    simp only [formulaRegisters, Drk.Logicality.NativeArithmetic.formulaRegisters,
      mem_removeRegister, Finset.mem_erase, ih]

theorem member_term_legacy (i : Nat) (a : ATerm) :
    member i (termRegisters a) = decide (i ∈ Drk.Logicality.NativeArithmetic.termRegisters a) := by
  apply Bool.eq_iff_iff.mpr
  exact (member_iff _ _).trans ((term_mem_legacy _ _).trans (Iff.intro of_decide_eq_true decide_eq_true).symm)

theorem member_formula_legacy (i : Nat) (φ : NFormula) :
    member i (formulaRegisters φ) = decide (i ∈ Drk.Logicality.NativeArithmetic.formulaRegisters φ) := by
  apply Bool.eq_iff_iff.mpr
  exact (member_iff _ _).trans ((formula_mem_legacy _ _).trans (Iff.intro of_decide_eq_true decide_eq_true).symm)

theorem termClosed_legacy (a : ATerm) :
    termClosed a = true ↔ Drk.Logicality.NativeArithmetic.termRegisters a = ∅ := by
  rw [termClosed_iff, Finset.eq_empty_iff_forall_notMem]
  exact forall_congr' fun i => not_congr (term_mem_legacy i a)

theorem formulaClosed_legacy (φ : NFormula) :
    formulaClosed φ = true ↔ Drk.Logicality.NativeArithmetic.formulaRegisters φ = ∅ := by
  rw [formulaClosed_iff, Finset.eq_empty_iff_forall_notMem]
  exact forall_congr' fun i => not_congr (formula_mem_legacy i φ)

/-- Equality includes every rejected shape, not only recognized/closed inputs. -/
theorem traceSupported_legacy (φ : NFormula) :
    traceSupported φ = Drk.Logicality.NativeArithmetic.traceSupported φ := by
  fun_induction traceSupported φ with
  | case1 a b => rfl
  | case2 a b ha hb | case3 a b ha hb =>
    exact congrArg₂ Bool.and ha hb
  | case4 i body ih => exact ih
  | case5 a b => rfl
  | case6 i k bound r s row ih =>
    simp only [Drk.Logicality.NativeArithmetic.traceSupported,
      member_term_legacy, decide_not, Bool.decide_and, ih, Bool.and_assoc]
  | case7 k a r b =>
    simp only [Drk.Logicality.NativeArithmetic.traceSupported,
      member_term_legacy, decide_not, Bool.decide_and, Bool.and_assoc]
  | case8 =>
    simp_all only [Drk.Logicality.NativeArithmetic.traceSupported]

/-- The recognized inductive fragment is exactly the inherited full fragment. -/
theorem recognized_legacy (φ : NFormula) : traceSupported φ = true ↔ TraceSupported φ := by
  rw [traceSupported_legacy]
  exact Drk.Logicality.NativeArithmetic.traceSupported_iff φ

end Concise.ConstructiveScope
