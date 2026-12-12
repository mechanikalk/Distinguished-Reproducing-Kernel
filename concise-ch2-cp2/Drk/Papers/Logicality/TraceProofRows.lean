import Drk.Papers.Logicality.TraceConstructorGraphs

/-! Fixed arithmetic rule clauses for the existing finite trace checker. Every
subroutine call expands to an already proved arithmetic graph. The bounded rule
checks a beta-coded chain of actual encoded list tails, including both endpoints. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations
def traceProofBaseCall : NFormula :=
  .existsReg 0 (.conj (.equal (.ref 0) (.ref 2)) uniformNProofTraceFormula)

theorem number_traceProofBaseCall (ρ : ℕ → ℕ) :
    numberFormula ρ traceProofBaseCall ↔ checkNProof (ρ 2) (ρ 1) = true := by
  simp only [traceProofBaseCall, numberFormula, number_uniformNProofTraceFormula, evalNumber]
  simp

def traceProofBaseRow : NFormula :=
  .conj (.equal (.ref 0) (.times (.lit 7) (.ref 2))) traceProofBaseCall

theorem number_traceProofBaseRow (ρ : ℕ → ℕ) :
    numberFormula ρ traceProofBaseRow ↔ ρ 0 = 7 * ρ 2 ∧ checkNProof (ρ 2) (ρ 1) = true := by
  simp only [traceProofBaseRow, numberFormula, evalNumber, number_traceProofBaseCall]

def traceProofLessCodeCall : NFormula :=
  (.existsReg 30
    (.conj (.equal (.ref 30) (.ref 4))
    (.existsReg 31
    (.conj (.equal (.ref 31) (.ref 10))
    (.existsReg 32
    (.conj (.equal (.ref 32) (.ref 11))
    (.existsReg 33
    (.conj (.equal (.ref 33) (.ref 9))
    (.existsReg 0
    (.conj (.equal (.ref 0) (.ref 30))
    (.existsReg 1
    (.conj (.equal (.ref 1) (.ref 31))
    (.existsReg 2
    (.conj (.equal (.ref 2) (.ref 32))
    (.existsReg 3
    (.conj (.equal (.ref 3) (.ref 33))
    lessAtCodeFormula))))))))))))))))

theorem number_traceProofLessCodeCall (ρ : ℕ → ℕ) :
    numberFormula ρ traceProofLessCodeCall ↔ ρ 9 = lessAtCode (ρ 4) (ρ 10) (ρ 11) := by
  simp only [traceProofLessCodeCall, numberFormula, number_lessAtCodeFormula, evalNumber]
  simp

def traceProofBoundCodeCall : NFormula :=
  (.existsReg 30
    (.conj (.equal (.ref 30) (.ref 2))
    (.existsReg 31
    (.conj (.equal (.ref 31) (.ref 3))
    (.existsReg 32
    (.conj (.equal (.ref 32) (.ref 4))
    (.existsReg 33
    (.conj (.equal (.ref 33) (.ref 5))
    (.existsReg 34
    (.conj (.equal (.ref 34) (.ref 1))
    (.existsReg 0
    (.conj (.equal (.ref 0) (.ref 30))
    (.existsReg 1
    (.conj (.equal (.ref 1) (.ref 31))
    (.existsReg 2
    (.conj (.equal (.ref 2) (.ref 32))
    (.existsReg 3
    (.conj (.equal (.ref 3) (.ref 33))
    (.existsReg 4
    (.conj (.equal (.ref 4) (.ref 34))
    boundedAtCodeFormula))))))))))))))))))))

theorem number_traceProofBoundCodeCall (ρ : ℕ → ℕ) :
    numberFormula ρ traceProofBoundCodeCall ↔ ρ 1 = boundedAtCode (ρ 2) (ρ 3) (ρ 4) (ρ 5) := by
  simp only [traceProofBoundCodeCall, numberFormula, number_boundedAtCodeFormula, evalNumber]
  simp

def traceProofChildSubstitutionCall : NFormula :=
  (.existsReg 30
    (.conj (.equal (.ref 30) (.ref 2))
    (.existsReg 31
    (.conj (.equal (.ref 31) (.ref 17))
    (.existsReg 32
    (.conj (.equal (.ref 32) (.ref 5))
    (.existsReg 33
    (.conj (.equal (.ref 33) (.ref 20))
    (.existsReg 0
    (.conj (.equal (.ref 0) (.ref 30))
    (.existsReg 1
    (.conj (.equal (.ref 1) (.ref 31))
    (.existsReg 2
    (.conj (.equal (.ref 2) (.ref 32))
    (.existsReg 3
    (.conj (.equal (.ref 3) (.ref 33))
    formulaSubstitutionTraceFormula))))))))))))))))

theorem number_traceProofChildSubstitutionCall (ρ : ℕ → ℕ) :
    numberFormula ρ traceProofChildSubstitutionCall ↔ ρ 20 = formulaSubstitutionValue (ρ 2) (ρ 17) (ρ 5) := by
  simp only [traceProofChildSubstitutionCall, numberFormula, number_formulaSubstitutionTraceFormula, evalNumber]
  simp

def traceProofNotLessRow : NFormula :=
  (.conj (pairFormula (.ref 10) (.ref 11) (.ref 3))
    (.conj (pairFormula (.ref 4) (.ref 3) (.ref 7))
    (.conj (.equal (.ref 0) (.plus (.times (.lit 7) (.ref 7)) (.lit 1)))
    (.conj (.equal (.ref 1) (.plus (.times (.lit 5) (.ref 9)) (.lit 3)))
    (.conj traceProofLessCodeCall
    (.conj (proofClosedCall 10 12)
    (.conj (proofClosedCall 11 13)
    (.conj (lessFormula (.lit 0) (.ref 12))
    (.conj (lessFormula (.lit 0) (.ref 13))
    (.neg (lessFormula (.ref 12) (.ref 13))))))))))))

theorem number_traceProofNotLessRow (ρ : ℕ → ℕ) :
    numberFormula ρ traceProofNotLessRow ↔
      ρ 3 = Nat.pair (ρ 10) (ρ 11) ∧ ρ 7 = Nat.pair (ρ 4) (ρ 3) ∧
      ρ 0 = 7 * ρ 7 + 1 ∧ ρ 1 = 5 * ρ 9 + 3 ∧
      ρ 9 = lessAtCode (ρ 4) (ρ 10) (ρ 11) ∧
      ρ 12 = closedEvaluationCode (ρ 10) ∧ ρ 13 = closedEvaluationCode (ρ 11) ∧
      0 < ρ 12 ∧ 0 < ρ 13 ∧ ¬ ρ 12 < ρ 13 := by
  simp only [traceProofNotLessRow, numberFormula, evalNumber, number_pairFormula,
    number_traceProofLessCodeCall, number_proofClosedCall ρ 10 12 (by decide) (by decide),
    number_proofClosedCall ρ 11 13 (by decide) (by decide), number_lessFormula]

def traceProofChainRow : NFormula :=
  (.existsReg 18
    (.existsReg 19
    (.existsReg 20
    (.existsReg 21
    (.conj (betaFormula (.ref 7) (.ref 17) (.plus (.ref 21) (.lit 1)))
    (.conj (pairFormula (.ref 18) (.ref 19) (.ref 21))
    (.conj (betaFormula (.ref 7) (.plus (.ref 17) (.lit 1)) (.ref 19))
    (.conj (betaFormula (.ref 15) (.ref 18) (.plus (.ref 20) (.lit 1)))
    traceProofChildSubstitutionCall))))))))

theorem number_traceProofChainRow (ρ : ℕ → ℕ) :
    numberFormula ρ traceProofChainRow ↔
      ∃ head tail, Nat.beta (ρ 7) (ρ 17) = Nat.pair head tail + 1 ∧
        Nat.beta (ρ 7) (ρ 17 + 1) = tail ∧
        Nat.beta (ρ 15) head = formulaSubstitutionValue (ρ 2) (ρ 17) (ρ 5) + 1 := by
  simp only [traceProofChainRow, numberFormula, number_betaFormula, number_pairFormula,
    number_traceProofChildSubstitutionCall, evalNumber]
  simp only [Function.update_apply]
  norm_num only
  simp only [ite_true, ite_false]
  constructor
  · rintro ⟨head, tail, result, payload, hp, he, ht, hv, hf⟩
    exact ⟨head, tail, by omega, ht.symm, by omega⟩
  · rintro ⟨head, tail, hp, ht, hv⟩
    exact ⟨head, tail, formulaSubstitutionValue (ρ 2) (ρ 17) (ρ 5), Nat.pair head tail,
      hp.symm, rfl, ht.symm, hv.symm, rfl⟩

def traceProofChainFormula : NFormula :=
  .conj (betaFormula (.ref 7) (.lit 0) (.ref 6))
    (.conj (betaFormula (.ref 7) (.plus (.ref 8) (.lit 1)) (.lit 0))
      (.neg (.existsReg 17 (.conj (.neg (lessFormula (.ref 8) (.ref 17)))
        (.neg traceProofChainRow)))))

theorem number_traceProofChainFormula (ρ : ℕ → ℕ) :
    numberFormula ρ traceProofChainFormula ↔
      Nat.beta (ρ 7) 0 = ρ 6 ∧ Nat.beta (ρ 7) (ρ 8 + 1) = 0 ∧
        ∀ j, j ≤ ρ 8 → ∃ head tail, Nat.beta (ρ 7) j = Nat.pair head tail + 1 ∧
          Nat.beta (ρ 7) (j + 1) = tail ∧
          Nat.beta (ρ 15) head = formulaSubstitutionValue (ρ 2) j (ρ 5) + 1 := by
  simp only [traceProofChainFormula, numberFormula, number_betaFormula,
    number_lessFormula, evalNumber]
  simp only [Function.update_apply]
  norm_num only
  simp only [ite_true, ite_false, not_exists, not_and, not_not, Nat.not_lt]
  simp only [number_traceProofChainRow, Function.update_apply]
  norm_num only
  simp only [ite_true, ite_false, eq_comm]

def traceProofBoundRow : NFormula :=
  (.conj (pairFormula (.ref 5) (.ref 6) (.ref 10))
    (.conj (pairFormula (.ref 4) (.ref 10) (.ref 11))
    (.conj (pairFormula (.ref 3) (.ref 11) (.ref 12))
    (.conj (pairFormula (.ref 2) (.ref 12) (.ref 13))
    (.conj (.equal (.ref 0) (.plus (.times (.lit 7) (.ref 13)) (.lit 6)))
    (.conj (.neg (.equal (.ref 3) (.ref 2)))
    (.conj (proofClosedCall 4 9)
    (.conj (.equal (.ref 9) (.plus (.ref 8) (.lit 1)))
    (.conj traceProofBoundCodeCall
    traceProofChainFormula)))))))))

theorem number_traceProofBoundRow (ρ : ℕ → ℕ) :
    numberFormula ρ traceProofBoundRow ↔
      ρ 10 = Nat.pair (ρ 5) (ρ 6) ∧ ρ 11 = Nat.pair (ρ 4) (ρ 10) ∧
      ρ 12 = Nat.pair (ρ 3) (ρ 11) ∧ ρ 13 = Nat.pair (ρ 2) (ρ 12) ∧
      ρ 0 = 7 * ρ 13 + 6 ∧ ρ 3 ≠ ρ 2 ∧
      ρ 9 = closedEvaluationCode (ρ 4) ∧ ρ 9 = ρ 8 + 1 ∧
      ρ 1 = boundedAtCode (ρ 2) (ρ 3) (ρ 4) (ρ 5) ∧
      Nat.beta (ρ 7) 0 = ρ 6 ∧ Nat.beta (ρ 7) (ρ 8 + 1) = 0 ∧
        ∀ j, j ≤ ρ 8 → ∃ head tail, Nat.beta (ρ 7) j = Nat.pair head tail + 1 ∧
          Nat.beta (ρ 7) (j + 1) = tail ∧
          Nat.beta (ρ 15) head = formulaSubstitutionValue (ρ 2) j (ρ 5) + 1 := by
  simp only [traceProofBoundRow, numberFormula, evalNumber, number_pairFormula,
    number_traceProofBoundCodeCall, number_traceProofChainFormula,
    number_proofClosedCall ρ 4 9 (by decide) (by decide)]

def traceProofRuleFormula : NFormula :=
  .disj traceProofBaseRow (.disj traceProofNotLessRow (.disj nProofConjRow
    (.disj nProofDisjLeftRow (.disj nProofDisjRightRow (.disj nProofExistsRow traceProofBoundRow)))))

end Drk.Logicality.NativeArithmetic
