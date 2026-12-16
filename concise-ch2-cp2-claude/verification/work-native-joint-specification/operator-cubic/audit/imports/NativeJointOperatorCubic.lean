import NativeJointOperatorScalarsQuotient
import Concise.PolynomialSemanticsCore

/-! Finite powers and the existing compact cubic certificate interpreted in
the constructed operator ring. No complex scalar carrier or field laws enter
this interpretation. The point group and quarter-turn remain supplied, and
this does not identify the new ring with the original CH2/CP2 scalar field. -/
namespace Concise.NativeJointOperatorCubic
open NativeJointOperatorScalarsCore NativeJointOperatorScalarsQuotient
universe u
variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G)

/-- Each algebraic field is supplied by an already derived operator equation. -/
def interpretation : PolynomialSemanticsCore.Interpretation (Scalar G J) where
  zero := zero G J
  one := one G J
  add := add G J
  mul := mul G J
  add_assoc := add_assoc G J
  add_comm := add_comm G J
  add_zero := add_zero G J
  mul_assoc := mul_assoc G J
  mul_comm := mul_comm G J
  mul_one := mul_one G J
  mul_zero := mul_zero G J
  mul_add := mul_add G J

def power (a : Scalar G J) (n : Nat) : Scalar G J :=
  PolynomialSemanticsCore.power (interpretation G J) a n

theorem power_zero (a : Scalar G J) : power G J a 0 = one G J := rfl
theorem power_succ (a : Scalar G J) (n : Nat) :
    power G J a (n + 1) = mul G J (power G J a n) a := rfl
theorem power_add (a : Scalar G J) (m n : Nat) :
    power G J a (m + n) = mul G J (power G J a m) (power G J a n) :=
  PolynomialSemanticsCore.power_add (interpretation G J) a m n

theorem action_mul (a b : Scalar G J) (x : Point) :
    act G J (mul G J a b) x = act G J a (act G J b x) :=
  Quotient.inductionOn₂ a b (fun _ _ => rfl)

def iterate (f : Point → Point) : Nat → Point → Point
  | 0, x => x
  | n + 1, x => iterate f n (f x)

/-- Exponentiation is repeated application of the constructed point action. -/
theorem power_action (a : Scalar G J) (n : Nat) (x : Point) :
    act G J (power G J a n) x = iterate (act G J a) n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [power_succ, action_mul]
    exact ih (act G J a x)

theorem imag_power_two : power G J (imag G J) 2 = neg G J (one G J) := by
  change mul G J (mul G J (one G J) (imag G J)) (imag G J) = _
  rw [one_mul]
  exact imag_square G J

/-- The same ten-row cubic table is now valid in the constructed operator ring. -/
theorem compact_cubic (a b : Scalar G J) :
    power G J (add G J (add G J (one G J) a) b) 3 =
      PolynomialSemanticsCore.evaluateTable (interpretation G J) a b CompactCubicCore.table :=
  PolynomialSemanticsCore.cubic_certificate (interpretation G J) a b

theorem compact_cubic_action (a b : Scalar G J) (x : Point) :
    iterate (act G J (add G J (add G J (one G J) a) b)) 3 x =
      act G J (PolynomialSemanticsCore.evaluateTable (interpretation G J) a b
        CompactCubicCore.table) x :=
  (power_action G J _ 3 x).symm.trans (congrArg (fun s => act G J s x) (compact_cubic G J a b))

end Concise.NativeJointOperatorCubic
