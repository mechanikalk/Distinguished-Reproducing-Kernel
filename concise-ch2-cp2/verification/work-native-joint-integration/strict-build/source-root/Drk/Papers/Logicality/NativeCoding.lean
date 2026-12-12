import Drk.Papers.Logicality.NativeEquations
import Mathlib.Data.Nat.Pairing

/-! Effective, reversible codes for the derived native equational fragment.
These are syntax and normalization certificates, not an assumed arithmetic
proof predicate or a claimed internal arithmetization of all logical content. -/

namespace Drk.Logicality.NativeEquations

/-- Tags and pairing give an executable code, independent of any meaning. -/
def encodeTerm : Term → ℕ
  | .zero => 0
  | .var i => 4 * i + 1
  | .add a b => 4 * Nat.pair (encodeTerm a) (encodeTerm b) + 2
  | .neg a => 4 * encodeTerm a + 3

/-- Invalid tags and invalid recursive subcodes are rejected. -/
def decodeTerm (n : ℕ) : Option Term :=
  if n = 0 then some .zero
  else if n % 4 = 1 then some (.var (n / 4))
  else if n % 4 = 2 then do
    let a ← decodeTerm (Nat.unpair (n / 4)).1
    let b ← decodeTerm (Nat.unpair (n / 4)).2
    return .add a b
  else if n % 4 = 3 then do
    let a ← decodeTerm (n / 4)
    return .neg a
  else none
termination_by n
decreasing_by
  all_goals have hl := Nat.unpair_left_le (n / 4)
  all_goals have hr := Nat.unpair_right_le (n / 4)
  all_goals omega

theorem decode_encodeTerm (t : Term) : decodeTerm (encodeTerm t) = some t := by
  induction t with
  | zero => rw [encodeTerm, decodeTerm]; rfl
  | var i => rw [encodeTerm, decodeTerm]; simp; omega
  | add a b ha hb =>
    rw [encodeTerm, decodeTerm]
    simp [Nat.add_mod, Nat.mul_add_div, ha, hb]
  | neg a ha =>
    rw [encodeTerm, decodeTerm]
    simp [Nat.add_mod, Nat.mul_add_div, ha]

theorem encodeTerm_injective : Function.Injective encodeTerm := by
  intro a b h
  have := congrArg decodeTerm h
  simpa only [decode_encodeTerm, Option.some.injEq] using this

/-- A sentence code retains both terms, including their complete syntax. -/
def encodeSentence (e : Sentence) : ℕ := Nat.pair (encodeTerm e.1) (encodeTerm e.2)

def decodeSentence (n : ℕ) : Option Sentence := do
  let a ← decodeTerm (Nat.unpair n).1
  let b ← decodeTerm (Nat.unpair n).2
  return (a, b)

theorem decode_encodeSentence (e : Sentence) : decodeSentence (encodeSentence e) = some e := by
  simp [decodeSentence, encodeSentence, decode_encodeTerm]

theorem encodeSentence_injective : Function.Injective encodeSentence := by
  intro a b h
  have := congrArg decodeSentence h
  simpa only [decode_encodeSentence, Option.some.injEq] using this

/-- The code itself is a finite normalization certificate. Checking it decodes
syntax and calculates coefficients; no semantic oracle or proof field is used. -/
def checkCode (n : ℕ) : Bool :=
  match decodeSentence n with
  | none => false
  | some e => check e

theorem checkCode_encodeSentence (e : Sentence) : checkCode (encodeSentence e) = check e := by
  simp [checkCode, decode_encodeSentence]

/-- Exactly what the certificate proves: universal native additive validity. -/
-- Review role: MAIN | Logicality.NativeEquations.checkCode_iff_valid
theorem checkCode_iff_valid (compact : Bool) (n : ℕ) :
    checkCode n = true ↔ ∃ e, decodeSentence n = some e ∧ Valid compact e := by
  cases h : decodeSentence n with
  | none => simp [checkCode, h]
  | some e => simp [checkCode, h, check_iff_valid compact]

end Drk.Logicality.NativeEquations
