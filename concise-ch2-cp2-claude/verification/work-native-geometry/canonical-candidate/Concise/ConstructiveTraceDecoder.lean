import Concise.ConstructiveNProofDecoder
import Drk.Papers.Logicality.TraceProofCoding

/-! The unchanged seven-tag TraceProof format and zero/cons child-list format,
with mutual structural fuel. Only this Trace/list recursion consumes its fuel;
NProof, formula and arithmetic payloads invoke independent total wrappers.
No bound, row, length, binder-distinctness or acceptance test is added to parsing. -/
namespace Concise.ConstructiveCodecs
open Drk.Logicality.NativeArithmetic

mutual
  def decodeTraceProofFuel : Nat → Nat → Option TraceProof
    | 0, _ => none
    | fuel + 1, n =>
      if n % 7 = 0 then do return .base (← decodeNProof (n / 7))
      else if n % 7 = 1 then do
        let e ← decodeEquation (n / 7).unpair.2
        return .closedNotLess (n / 7).unpair.1 e.1 e.2
      else if n % 7 = 2 then do
        return .conj (← decodeTraceProofFuel fuel (n / 7).unpair.1)
          (← decodeTraceProofFuel fuel (n / 7).unpair.2)
      else if n % 7 = 3 then do
        return .disjLeft (← decodeTraceProofFuel fuel (n / 7).unpair.1)
          (← decodeNFormula (n / 7).unpair.2)
      else if n % 7 = 4 then do
        return .disjRight (← decodeNFormula (n / 7).unpair.1)
          (← decodeTraceProofFuel fuel (n / 7).unpair.2)
      else if n % 7 = 5 then do
        return .existsIntro (n / 7).unpair.1 (n / 7).unpair.2.unpair.1
          (← decodeNFormula (n / 7).unpair.2.unpair.2.unpair.1)
          (← decodeTraceProofFuel fuel (n / 7).unpair.2.unpair.2.unpair.2)
      else if n % 7 = 6 then do
        return .bounded (n / 7).unpair.1 (n / 7).unpair.2.unpair.1
          (← decodeATerm (n / 7).unpair.2.unpair.2.unpair.1)
          (← decodeNFormula (n / 7).unpair.2.unpair.2.unpair.2.unpair.1)
          (← decodeTraceChildrenFuel fuel (n / 7).unpair.2.unpair.2.unpair.2.unpair.2)
      else none
    termination_by structural fuel _ => fuel

  def decodeTraceChildrenFuel : Nat → Nat → Option (List TraceProof)
    | 0, _ => none
    | fuel + 1, n =>
      if n = 0 then some [] else do
        return (← decodeTraceProofFuel fuel (n - 1).unpair.1) ::
          (← decodeTraceChildrenFuel fuel (n - 1).unpair.2)
    termination_by structural fuel _ => fuel
end

def decodeTraceProof (n : Nat) : Option TraceProof := decodeTraceProofFuel (n + 1) n

def decodeTraceChildren (n : Nat) : Option (List TraceProof) := decodeTraceChildrenFuel (n + 1) n

private theorem decodeFuel_eq (fuel : Nat) :
    (∀ n, n < fuel → decodeTraceProofFuel fuel n = Drk.Logicality.NativeArithmetic.decodeTraceProof n) ∧
    (∀ n, n < fuel → decodeTraceChildrenFuel fuel n = Drk.Logicality.NativeArithmetic.decodeTraceChildren n) := by
  induction fuel with
  | zero => constructor <;> intro n h <;> omega
  | succ fuel ih =>
    constructor
    · intro n h
      rw [decodeTraceProofFuel, Drk.Logicality.NativeArithmetic.decodeTraceProof]
      simp only [decodeNProof_eq, decodeEquation_eq, decodeNFormula_eq, decodeATerm_eq]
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
        have hrrrr : (n / 7).unpair.2.unpair.2.unpair.2.unpair.2 < fuel := by
          have hu := Nat.unpair_right_le (n / 7).unpair.2.unpair.2.unpair.2
          omega
        rw [ih.1 _ hl, ih.1 _ hr, ih.1 _ hrrr, ih.2 _ hrrrr]
    · intro n h
      rw [decodeTraceChildrenFuel, Drk.Logicality.NativeArithmetic.decodeTraceChildren]
      by_cases h0 : n = 0
      · simp only [h0, if_true]
      · simp only [h0, if_false]
        have hl : (n - 1).unpair.1 < fuel := by
          have hu := Nat.unpair_left_le (n - 1)
          omega
        have hr : (n - 1).unpair.2 < fuel := by
          have hu := Nat.unpair_right_le (n - 1)
          omega
        rw [ih.1 _ hl, ih.2 _ hr]

theorem decodeTraceProofFuel_eq (fuel n : Nat) (h : n < fuel) :
    decodeTraceProofFuel fuel n = Drk.Logicality.NativeArithmetic.decodeTraceProof n :=
  (decodeFuel_eq fuel).1 n h

theorem decodeTraceChildrenFuel_eq (fuel n : Nat) (h : n < fuel) :
    decodeTraceChildrenFuel fuel n = Drk.Logicality.NativeArithmetic.decodeTraceChildren n :=
  (decodeFuel_eq fuel).2 n h

theorem decodeTraceProof_eq (n : Nat) :
    decodeTraceProof n = Drk.Logicality.NativeArithmetic.decodeTraceProof n :=
  decodeTraceProofFuel_eq (n + 1) n (Nat.lt_succ_self n)

theorem decodeTraceChildren_eq (n : Nat) :
    decodeTraceChildren n = Drk.Logicality.NativeArithmetic.decodeTraceChildren n :=
  decodeTraceChildrenFuel_eq (n + 1) n (Nat.lt_succ_self n)

end Concise.ConstructiveCodecs
