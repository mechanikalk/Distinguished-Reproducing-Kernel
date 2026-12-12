import Concise.ConstructiveArithmeticDecoder
import Drk.Papers.Logicality.FormulaCoding

/-! Exact five-tag formula decoding with an independent formula recursion
budget. Equality payloads use the previously verified total equation wrapper;
register indices and all body syntax are preserved. No raw proof checker or
semantic interpretation is replaced. -/
namespace Concise.ConstructiveCodecs
open Drk.Logicality.NativeArithmetic

def decodeNFormulaFuel : Nat → Nat → Option NFormula
  | 0, _ => none
  | fuel + 1, n =>
    if n % 5 = 0 then do
      let e ← decodeEquation (n / 5)
      return .equal e.1 e.2
    else if n % 5 = 1 then do
      let a ← decodeNFormulaFuel fuel (Nat.unpair (n / 5)).1
      let b ← decodeNFormulaFuel fuel (Nat.unpair (n / 5)).2
      return .conj a b
    else if n % 5 = 2 then do
      let a ← decodeNFormulaFuel fuel (Nat.unpair (n / 5)).1
      let b ← decodeNFormulaFuel fuel (Nat.unpair (n / 5)).2
      return .disj a b
    else if n % 5 = 3 then do
      let a ← decodeNFormulaFuel fuel (n / 5)
      return .neg a
    else if n % 5 = 4 then do
      let body ← decodeNFormulaFuel fuel (Nat.unpair (n / 5)).2
      return .existsReg (Nat.unpair (n / 5)).1 body
    else none
  termination_by structural fuel _ => fuel

/-- Every numerical input receives its own sufficient formula budget. -/
def decodeNFormula (n : Nat) : Option NFormula := decodeNFormulaFuel (n + 1) n

/-- Exact formula syntax for every code within the structural budget. -/
theorem decodeNFormulaFuel_eq (fuel n : Nat) (h : n < fuel) :
    decodeNFormulaFuel fuel n = Drk.Logicality.NativeArithmetic.decodeNFormula n := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    rw [decodeNFormulaFuel, Drk.Logicality.NativeArithmetic.decodeNFormula]
    by_cases h0 : n % 5 = 0
    · simp only [h0, if_true, decodeEquation_eq]
    · simp only [h0, if_false]
      have hd : n / 5 < n := by omega
      have hf : n / 5 < fuel := by omega
      have hl : (Nat.unpair (n / 5)).1 < fuel := by
        have hu := Nat.unpair_left_le (n / 5)
        omega
      have hr : (Nat.unpair (n / 5)).2 < fuel := by
        have hu := Nat.unpair_right_le (n / 5)
        omega
      rw [ih _ hl, ih _ hr, ih _ hf]

/-- Arbitrary-input equality, including all binders and reference terms, with
no fuel, well-formedness, closedness or proof-acceptance premise. -/
theorem decodeNFormula_eq (n : Nat) :
    decodeNFormula n = Drk.Logicality.NativeArithmetic.decodeNFormula n :=
  decodeNFormulaFuel_eq (n + 1) n (Nat.lt_succ_self n)

end Concise.ConstructiveCodecs
