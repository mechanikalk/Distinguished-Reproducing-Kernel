import Drk.Papers.Logicality.QuantifiedProofChecking

/-! Syntactic scope facts for exact numeral instances of trace formulas. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

theorem closedValue_of_termRegisters_eq_empty (ρ : ℕ → ℕ) (a : ATerm)
    (h : termRegisters a = ∅) : closedValue a = some (evalNumber ρ a) := by
  induction a with
  | lit n => rfl
  | ref i => simp [termRegisters] at h
  | plus a b ha hb | times a b ha hb =>
    simp only [termRegisters, Finset.union_eq_empty] at h
    simp [closedValue, evalNumber, ha h.1, hb h.2]

theorem termRegisters_substituteNumeral (i n : ℕ) (a : ATerm) :
    termRegisters (substituteA i (.lit n) a) = (termRegisters a).erase i := by
  induction a with
  | lit m => simp [substituteA, termRegisters]
  | ref j =>
    by_cases h : j = i
    · subst j; simp [substituteA, termRegisters]
    · simp [substituteA, termRegisters, h, Ne.symm h]
  | plus a b ha hb | times a b ha hb =>
    simp only [substituteA, termRegisters, ha, hb, Finset.erase_union_distrib]

theorem formulaRegisters_substituteNFormula (i n : ℕ) (φ : NFormula) :
    formulaRegisters (substituteNFormula i n φ) = (formulaRegisters φ).erase i := by
  induction φ with
  | equal a b =>
    simp only [substituteNFormula, formulaRegisters, termRegisters_substituteNumeral,
      Finset.erase_union_distrib]
  | conj a b ha hb | disj a b ha hb =>
    simp only [substituteNFormula, formulaRegisters, ha, hb, Finset.erase_union_distrib]
  | neg a ha => exact ha
  | existsReg j body ih =>
    by_cases h : j = i
    · subst j; simp [substituteNFormula, formulaRegisters]
    · simp only [substituteNFormula, h, if_false, formulaRegisters, ih, Finset.erase_right_comm]

theorem substituteA_numeral_of_not_mem (i n : ℕ) (a : ATerm)
    (hi : i ∉ termRegisters a) : substituteA i (.lit n) a = a := by
  induction a with
  | lit m => rfl
  | ref j =>
    have h : j ≠ i := by simpa [termRegisters, eq_comm] using hi
    simp [substituteA, h]
  | plus a b ha hb | times a b ha hb =>
    simp only [termRegisters, Finset.mem_union, not_or] at hi
    simp only [substituteA, ha hi.1, hb hi.2]

end Drk.Logicality.NativeArithmetic
