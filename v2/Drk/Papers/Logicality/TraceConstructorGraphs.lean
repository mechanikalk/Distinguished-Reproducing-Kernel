import Drk.Papers.Logicality.InternalRepresentation

/-! Arithmetic graphs of the actual retained-binder syntax constructors used by
TraceProof. All pairing is expanded with the existing arithmetic formula. These
are code-construction graphs, not new formula atoms or truth certificates. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

/-- Exact code of order syntax with a specified, retained binder. -/
def lessAtCode (k a b : ℕ) : ℕ :=
  5 * Nat.pair k (5 * Nat.pair (4 * Nat.pair (4 * Nat.pair a (4 * k + 1) + 2) 4 + 2) b) + 4

/-- Exact code of the expanded bounded-universal syntax. -/
def boundedAtCode (i k bound row : ℕ) : ℕ :=
  5 * (5 * Nat.pair i
    (5 * Nat.pair (5 * lessAtCode k bound (4 * i + 1) + 3) (5 * row + 3) + 1) + 4) + 3

theorem encodeNFormula_lessAt (k : ℕ) (a b : ATerm) :
    encodeNFormula (lessAt k a b) = lessAtCode k (encodeATerm a) (encodeATerm b) := rfl

theorem encodeNFormula_boundedAt (i k : ℕ) (bound : ATerm) (row : NFormula) :
    encodeNFormula (boundedAt i k bound row) =
      boundedAtCode i k (encodeATerm bound) (encodeNFormula row) := rfl

/-- Inputs 0,1,2 are binder and term codes; output 3 is the formula code. -/
def lessAtCodeFormula : NFormula :=
  .existsReg 20 (.conj
    (pairFormula (.ref 1) (.plus (.times (.lit 4) (.ref 0)) (.lit 1)) (.ref 20))
    (.existsReg 21 (.conj
      (pairFormula (.plus (.times (.lit 4) (.ref 20)) (.lit 2)) (.lit 4) (.ref 21))
      (.existsReg 22 (.conj
        (pairFormula (.plus (.times (.lit 4) (.ref 21)) (.lit 2)) (.ref 2) (.ref 22))
        (.existsReg 23 (.conj
          (pairFormula (.ref 0) (.times (.lit 5) (.ref 22)) (.ref 23))
          (.equal (.ref 3) (.plus (.times (.lit 5) (.ref 23)) (.lit 4))))))))))

theorem number_lessAtCodeFormula (ρ : ℕ → ℕ) :
    numberFormula ρ lessAtCodeFormula ↔ ρ 3 = lessAtCode (ρ 0) (ρ 1) (ρ 2) := by
  simp only [lessAtCodeFormula, numberFormula, number_pairFormula, evalNumber]
  simp [lessAtCode]

/-- Inputs 0,1,2,3 are row binder, order binder, bound code and body code;
output 4 is the exact bounded formula code. No binder is freshly recomputed. -/
def boundedAtCodeFormula : NFormula :=
  .existsReg 20 (.conj
    (pairFormula (.ref 2) (.plus (.times (.lit 4) (.ref 1)) (.lit 1)) (.ref 20))
    (.existsReg 21 (.conj
      (pairFormula (.plus (.times (.lit 4) (.ref 20)) (.lit 2)) (.lit 4) (.ref 21))
      (.existsReg 22 (.conj
        (pairFormula (.plus (.times (.lit 4) (.ref 21)) (.lit 2))
          (.plus (.times (.lit 4) (.ref 0)) (.lit 1)) (.ref 22))
        (.existsReg 23 (.conj
          (pairFormula (.ref 1) (.times (.lit 5) (.ref 22)) (.ref 23))
          (.existsReg 24 (.conj
            (pairFormula (.plus (.times (.lit 5)
                (.plus (.times (.lit 5) (.ref 23)) (.lit 4))) (.lit 3))
              (.plus (.times (.lit 5) (.ref 3)) (.lit 3)) (.ref 24))
            (.existsReg 25 (.conj
              (pairFormula (.ref 0) (.plus (.times (.lit 5) (.ref 24)) (.lit 1)) (.ref 25))
              (.equal (.ref 4) (.plus (.times (.lit 5)
                (.plus (.times (.lit 5) (.ref 25)) (.lit 4))) (.lit 3))))))))))))))

theorem number_boundedAtCodeFormula (ρ : ℕ → ℕ) :
    numberFormula ρ boundedAtCodeFormula ↔
      ρ 4 = boundedAtCode (ρ 0) (ρ 1) (ρ 2) (ρ 3) := by
  simp only [boundedAtCodeFormula, numberFormula, number_pairFormula, evalNumber]
  simp [boundedAtCode, lessAtCode]

theorem formulaRegisters_lessAtCodeFormula :
    formulaRegisters lessAtCodeFormula = {0, 1, 2, 3} := by decide

theorem formulaRegisters_boundedAtCodeFormula :
    formulaRegisters boundedAtCodeFormula = {0, 1, 2, 3, 4} := by decide

theorem traceSupported_lessAtCodeFormula : traceSupported lessAtCodeFormula = true := by decide

theorem traceSupported_boundedAtCodeFormula : traceSupported boundedAtCodeFormula = true := by decide

end Drk.Logicality.NativeArithmetic
