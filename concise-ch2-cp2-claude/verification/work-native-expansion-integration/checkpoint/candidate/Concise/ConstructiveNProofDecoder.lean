import Concise.ConstructiveAProofDecoder
import Concise.ConstructiveFormulaDecoder
import Drk.Papers.Logicality.QuantifiedProofChecking

/-! Exact seven-tag quantified-proof decoding. Only recursive NProof children
consume this layer's fuel; arithmetic proofs, equations and formulas use their
own total wrappers. Binder indices, witnesses, unmodified bodies and proof
payloads are preserved without performing inference or substitution checks. -/
namespace Concise.ConstructiveCodecs
open Drk.Logicality.NativeArithmetic

def decodeNProofFuel : Nat → Nat → Option NProof
  | 0, _ => none
  | fuel + 1, n =>
    if n % 7 = 0 then do return .eq (← decodeAProof (n / 7))
    else if n % 7 = 1 then do
      let e ← decodeEquation (n / 7); return .neqClosed e.1 e.2
    else if n % 7 = 2 then do
      return .conj (← decodeNProofFuel fuel (n / 7).unpair.1)
        (← decodeNProofFuel fuel (n / 7).unpair.2)
    else if n % 7 = 3 then do
      return .disjLeft (← decodeNProofFuel fuel (n / 7).unpair.1)
        (← decodeNFormula (n / 7).unpair.2)
    else if n % 7 = 4 then do
      return .disjRight (← decodeNFormula (n / 7).unpair.1)
        (← decodeNProofFuel fuel (n / 7).unpair.2)
    else if n % 7 = 5 then do
      return .existsIntro (n / 7).unpair.1 (n / 7).unpair.2.unpair.1
        (← decodeNFormula (n / 7).unpair.2.unpair.2.unpair.1)
        (← decodeNProofFuel fuel (n / 7).unpair.2.unpair.2.unpair.2)
    else if n % 7 = 6 then do
      return .allIntro (n / 7).unpair.1 (← decodeNProofFuel fuel (n / 7).unpair.2)
    else none
  termination_by structural fuel _ => fuel

/-- All raw inputs receive an independent sufficient quantified-proof budget. -/
def decodeNProof (n : Nat) : Option NProof := decodeNProofFuel (n + 1) n

/-- Every constructor and complete payload agree at every adequate fuel. -/
theorem decodeNProofFuel_eq (fuel n : Nat) (h : n < fuel) :
    decodeNProofFuel fuel n = Drk.Logicality.NativeArithmetic.decodeNProof n := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    rw [decodeNProofFuel, Drk.Logicality.NativeArithmetic.decodeNProof]
    simp only [decodeAProof_eq, decodeEquation_eq, decodeNFormula_eq]
    by_cases h0 : n % 7 = 0
    · simp only [h0, if_true]
    · simp only [h0, if_false]
      have hd : n / 7 < n := by omega
      have hl : (n / 7).unpair.1 < fuel := by
        have hu := Nat.unpair_left_le (n / 7)
        omega
      have hr : (n / 7).unpair.2 < fuel := by
        have hu := Nat.unpair_right_le (n / 7)
        omega
      have hrr : (n / 7).unpair.2.unpair.2 < fuel := by
        have hu := Nat.unpair_right_le (n / 7).unpair.2
        omega
      have hrrr : (n / 7).unpair.2.unpair.2.unpair.2 < fuel := by
        have hu := Nat.unpair_right_le (n / 7).unpair.2.unpair.2
        omega
      rw [ih _ hl, ih _ hr, ih _ hrrr]

/-- Exact Option equality for every natural code, including proof syntax whose
later inference rejects a closed inequality or substituted-body mismatch. -/
theorem decodeNProof_eq (n : Nat) :
    decodeNProof n = Drk.Logicality.NativeArithmetic.decodeNProof n :=
  decodeNProofFuel_eq (n + 1) n (Nat.lt_succ_self n)

end Concise.ConstructiveCodecs
