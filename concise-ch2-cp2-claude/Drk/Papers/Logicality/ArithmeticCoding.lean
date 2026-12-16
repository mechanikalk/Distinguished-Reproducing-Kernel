import Drk.Papers.Logicality.NativeArithmetic

/-! Effective codes and NUMERICAL substitution for native arithmetic terms.
A numeral inserted by substitution denotes the corresponding native kernel
section, with the same full-state interpretation. Self-substitution is the
syntactic operation needed on the route to diagonalization; it is not yet a
fixed-point theorem for a formula expressing its own provability. -/

namespace Drk.Logicality.NativeArithmetic

open NativeEquations

def encodeATerm : ATerm → ℕ
  | .lit n => 4 * n
  | .ref i => 4 * i + 1
  | .plus a b => 4 * Nat.pair (encodeATerm a) (encodeATerm b) + 2
  | .times a b => 4 * Nat.pair (encodeATerm a) (encodeATerm b) + 3

def decodeATerm (n : ℕ) : Option ATerm :=
  if n % 4 = 0 then some (.lit (n / 4))
  else if n % 4 = 1 then some (.ref (n / 4))
  else if n % 4 = 2 then do
    let a ← decodeATerm (Nat.unpair (n / 4)).1
    let b ← decodeATerm (Nat.unpair (n / 4)).2
    return .plus a b
  else if n % 4 = 3 then do
    let a ← decodeATerm (Nat.unpair (n / 4)).1
    let b ← decodeATerm (Nat.unpair (n / 4)).2
    return .times a b
  else none
termination_by n
decreasing_by
  all_goals have hl := Nat.unpair_left_le (n / 4)
  all_goals have hr := Nat.unpair_right_le (n / 4)
  all_goals omega

theorem decode_encodeATerm (a : ATerm) : decodeATerm (encodeATerm a) = some a := by
  induction a with
  | lit n => rw [encodeATerm, decodeATerm]; simp
  | ref i => rw [encodeATerm, decodeATerm]; simp; omega
  | plus a b ha hb =>
    rw [encodeATerm, decodeATerm]
    simp [Nat.add_mod, Nat.mul_add_div, ha, hb]
  | times a b ha hb =>
    rw [encodeATerm, decodeATerm]
    simp [Nat.add_mod, Nat.mul_add_div, ha, hb]

theorem encodeATerm_injective : Function.Injective encodeATerm := by
  intro a b h
  simpa only [decode_encodeATerm, Option.some.injEq] using congrArg decodeATerm h

def encodeEquation (e : Equation) : ℕ := Nat.pair (encodeATerm e.1) (encodeATerm e.2)

def decodeEquation (n : ℕ) : Option Equation := do
  let a ← decodeATerm (Nat.unpair n).1
  let b ← decodeATerm (Nat.unpair n).2
  return (a, b)

theorem decode_encodeEquation (e : Equation) : decodeEquation (encodeEquation e) = some e := by
  simp [decodeEquation, encodeEquation, decode_encodeATerm]

theorem encodeEquation_injective : Function.Injective encodeEquation := by
  intro a b h
  simpa only [decode_encodeEquation, Option.some.injEq] using congrArg decodeEquation h

/-- Insert the actual numeral, not a reference named by the numeral. -/
def numericalSubstitutionCode (i sentenceCode n : ℕ) : Option ℕ := do
  let e ← decodeEquation sentenceCode
  return encodeEquation (substituteEquation i (.lit n) e)

theorem numericalSubstitutionCode_encode (i n : ℕ) (e : Equation) :
    numericalSubstitutionCode i (encodeEquation e) n =
      some (encodeEquation (substituteEquation i (.lit n) e)) := by
  simp [numericalSubstitutionCode, decode_encodeEquation]

/-- The effective diagonal SUBSTITUTION operation on equation codes. The result
is not called a Godel sentence: no represented provability predicate exists yet. -/
def selfSubstitutionCode (n : ℕ) : Option ℕ := numericalSubstitutionCode 0 n n

def selfInstance (e : Equation) : Equation :=
  substituteEquation 0 (.lit (encodeEquation e)) e

theorem selfSubstitutionCode_encode (e : Equation) :
    selfSubstitutionCode (encodeEquation e) = some (encodeEquation (selfInstance e)) :=
  numericalSubstitutionCode_encode 0 (encodeEquation e) e

theorem decode_selfSubstitution (e : Equation) :
    (selfSubstitutionCode (encodeEquation e)).bind decodeEquation = some (selfInstance e) := by
  rw [selfSubstitutionCode_encode]
  exact decode_encodeEquation _

/-- Numerical substitution has the native meaning supplied by the preceding
arithmetic construction; the theorem does not introduce an arithmetic model. -/
-- Review role: MAIN | Logicality.NativeArithmetic.numericalSubstitution_meaning
theorem numericalSubstitution_meaning {compact : Bool} (s : (datum compact).State)
    (i n : ℕ) (e : Equation) :
    ArithmeticHolds s (substituteEquation i (.lit n) e) ↔
      ArithmeticHolds (replaceArithmetic s i (.lit n)) e :=
  arithmeticHolds_substitute s i (.lit n) e

theorem replaced_numeral {compact : Bool} (s : (datum compact).State) (i n : ℕ) :
    (replaceArithmetic s i (.lit n)).content i = naturalSection compact n := by
  simp [replaceArithmetic, denoteA]

/-- This is the interpreted self-numeral instance, not semantic self-reference. -/
theorem selfInstance_meaning {compact : Bool} (s : (datum compact).State) (e : Equation) :
    ArithmeticHolds s (selfInstance e) ↔
      ArithmeticHolds (replaceArithmetic s 0 (.lit (encodeEquation e))) e :=
  numericalSubstitution_meaning s 0 (encodeEquation e) e

end Drk.Logicality.NativeArithmetic
