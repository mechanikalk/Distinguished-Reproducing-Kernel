import Concise.ConstructiveArithmeticDecoder
import Drk.Papers.Logicality.ArithmeticProofChecking

/-! Exact eight-tag arithmetic-proof decoding with structural fuel only for
recursive proof children. Term/equation payloads use their independent total
wrappers. Decoding preserves proof syntax, not a proof-validity condition;
no numerical checker or solution membership is changed. -/
namespace Concise.ConstructiveCodecs
open Drk.Logicality.NativeArithmetic

def decodeAProofFuel : Nat → Nat → Option AProof
  | 0, _ => none
  | fuel + 1, n =>
    if n % 8 = 0 then do return .refl (← decodeATerm (n / 8))
    else if n % 8 = 1 then do return .closed (← decodeEquation (n / 8))
    else if n % 8 = 2 then do return .symm (← decodeAProofFuel fuel (n / 8))
    else if n % 8 = 3 then do
      let p ← decodeAProofFuel fuel (Nat.unpair (n / 8)).1
      let q ← decodeAProofFuel fuel (Nat.unpair (n / 8)).2
      return .trans p q
    else if n % 8 = 4 then do
      let p ← decodeAProofFuel fuel (Nat.unpair (n / 8)).1
      let q ← decodeAProofFuel fuel (Nat.unpair (n / 8)).2
      return .plus p q
    else if n % 8 = 5 then do
      let p ← decodeAProofFuel fuel (Nat.unpair (n / 8)).1
      let q ← decodeAProofFuel fuel (Nat.unpair (n / 8)).2
      return .times p q
    else if n % 8 = 6 then do
      let a ← decodeATerm (Nat.unpair (Nat.unpair (n / 8)).2).1
      let p ← decodeAProofFuel fuel (Nat.unpair (Nat.unpair (n / 8)).2).2
      return .inst (Nat.unpair (n / 8)).1 a p
    else if n % 8 = 7 then do
      let e ← decodeEquation (n / 8)
      return .addComm e.1 e.2
    else none
  termination_by structural fuel _ => fuel

/-- Total wrapper on every raw natural input; callers supply no budget. -/
def decodeAProof (n : Nat) : Option AProof := decodeAProofFuel (n + 1) n

/-- Exact inherited Option result whenever the structural budget suffices. -/
theorem decodeAProofFuel_eq (fuel n : Nat) (h : n < fuel) :
    decodeAProofFuel fuel n = Drk.Logicality.NativeArithmetic.decodeAProof n := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    rw [decodeAProofFuel, Drk.Logicality.NativeArithmetic.decodeAProof]
    simp only [decodeATerm_eq, decodeEquation_eq]
    by_cases h0 : n % 8 = 0
    · simp only [h0, if_true]
    · simp only [h0, if_false]
      have hd : n / 8 < n := by omega
      have hf : n / 8 < fuel := by omega
      have hl : (Nat.unpair (n / 8)).1 < fuel := by
        have hu := Nat.unpair_left_le (n / 8)
        omega
      have hr : (Nat.unpair (n / 8)).2 < fuel := by
        have hu := Nat.unpair_right_le (n / 8)
        omega
      have hrr : (Nat.unpair (Nat.unpair (n / 8)).2).2 < fuel := by
        have hu := Nat.unpair_right_le (Nat.unpair (n / 8)).2
        omega
      rw [ih _ hf, ih _ hl, ih _ hr, ih _ hrr]

/-- Equality for every code, including syntax later rejected by inference.
There is no generated-code, well-formedness or accepted-proof premise. -/
theorem decodeAProof_eq (n : Nat) :
    decodeAProof n = Drk.Logicality.NativeArithmetic.decodeAProof n :=
  decodeAProofFuel_eq (n + 1) n (Nat.lt_succ_self n)

end Concise.ConstructiveCodecs
