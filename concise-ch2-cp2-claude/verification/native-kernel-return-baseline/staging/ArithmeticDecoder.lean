import Drk.Papers.Logicality.ArithmeticCoding

/-! Structural-fuel decoding on the unchanged native arithmetic syntax and
unchanged four numerical tags/payloads. The total wrapper chooses its own fuel;
no input bound is a premise of decoder equivalence. Compatibility proofs retain
inherited decoder/bound-lemma axioms. Existing raw checkers are not replaced. -/
namespace Concise.ConstructiveCodecsDraft
open Drk.Logicality.NativeArithmetic

/-- The fuel is solely the structural recursion argument; tag and payload
selection are exactly those of the inherited decoder. -/
def decodeATermFuel : Nat → Nat → Option ATerm
  | 0, _ => none
  | fuel + 1, n =>
    if n % 4 = 0 then some (.lit (n / 4))
    else if n % 4 = 1 then some (.ref (n / 4))
    else if n % 4 = 2 then do
      let a ← decodeATermFuel fuel (Nat.unpair (n / 4)).1
      let b ← decodeATermFuel fuel (Nat.unpair (n / 4)).2
      return .plus a b
    else if n % 4 = 3 then do
      let a ← decodeATermFuel fuel (Nat.unpair (n / 4)).1
      let b ← decodeATermFuel fuel (Nat.unpair (n / 4)).2
      return .times a b
    else none
  termination_by structural fuel _ => fuel

/-- A total numerical-input interface; callers never supply a fuel premise. -/
def decodeATerm (n : Nat) : Option ATerm := decodeATermFuel (n + 1) n

/-- Each term payload receives its own complete decoding budget. -/
def decodeEquation (n : Nat) : Option Equation := do
  let a ← decodeATerm (Nat.unpair n).1
  let b ← decodeATerm (Nat.unpair n).2
  return (a, b)

/-- Exact result for every input whose code is smaller than the structural
budget. This is an implementation adequacy lemma, not a parsing assumption. -/
theorem decodeATermFuel_eq (fuel n : Nat) (h : n < fuel) :
    decodeATermFuel fuel n = Drk.Logicality.NativeArithmetic.decodeATerm n := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    rw [decodeATermFuel, Drk.Logicality.NativeArithmetic.decodeATerm]
    by_cases h0 : n % 4 = 0
    · simp only [h0, if_true]
    · simp only [h0, if_false]
      by_cases h1 : n % 4 = 1
      · simp only [h1, if_true]
      · simp only [h1, if_false]
        have hd : n / 4 < n := by omega
        have hl : (Nat.unpair (n / 4)).1 < fuel := by
          have hu := Nat.unpair_left_le (n / 4)
          omega
        have hr : (Nat.unpair (n / 4)).2 < fuel := by
          have hu := Nat.unpair_right_le (n / 4)
          omega
        rw [ih _ hl, ih _ hr]

/-- Arbitrary-input Option equality, with no well-formedness hypothesis. -/
theorem decodeATerm_eq (n : Nat) :
    decodeATerm n = Drk.Logicality.NativeArithmetic.decodeATerm n :=
  decodeATermFuel_eq (n + 1) n (Nat.lt_succ_self n)

/-- Exact equality of both term payloads for every numerical equation code. -/
theorem decodeEquation_eq (n : Nat) :
    decodeEquation n = Drk.Logicality.NativeArithmetic.decodeEquation n := by
  simp only [decodeEquation, Drk.Logicality.NativeArithmetic.decodeEquation, decodeATerm_eq]

end Concise.ConstructiveCodecsDraft
