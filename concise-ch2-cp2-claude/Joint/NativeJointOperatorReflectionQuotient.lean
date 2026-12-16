import NativeJointOperatorReflectionCore
import NativeJointOperatorScalarsQuotient
set_option genInjectivity false

/-! The point reflection induces conjugation on the actual operator quotient.
No scalar-star laws are assumed; all are descended from the reflected action. -/
namespace Concise.NativeJointOperatorReflectionQuotient
open NativeJointOperatorScalarsCore NativeJointOperatorReflectionCore
open NativeJointOperatorScalarsQuotient
universe u
variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G)

def star (K : Reflection G J) : Scalar G J → Scalar G J := Quotient.lift
  (fun a => ofWord G J (conjugate a))
  (fun _ _ h => Quotient.sound (conjugate_respects G J K h))

variable (K : Reflection G J)

theorem star_action (a : Scalar G J) (x : Point) :
    act G J (star G J K a) x = K.act (act G J a (K.act x)) := by
  exact Quotient.inductionOn a (fun a => conjugate_action G J K a x)

theorem star_involutive (a : Scalar G J) : star G J K (star G J K a) = a := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (conjugate_involutive G J K a))

theorem star_zero : star G J K (zero G J) = zero G J :=
  Quotient.sound (conjugate_zero G J)

theorem star_one : star G J K (one G J) = one G J :=
  Quotient.sound (conjugate_one G J)

theorem star_imag : star G J K (imag G J) = neg G J (imag G J) :=
  Quotient.sound (conjugate_imag G J)

theorem star_neg (a : Scalar G J) : star G J K (neg G J a) = neg G J (star G J K a) := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (conjugate_neg G J a))

theorem star_add (a b : Scalar G J) :
    star G J K (add G J a b) = add G J (star G J K a) (star G J K b) := by
  exact Quotient.inductionOn₂ a b (fun a b => Quotient.sound (conjugate_add G J a b))

theorem star_mul (a b : Scalar G J) :
    star G J K (mul G J a b) = mul G J (star G J K a) (star G J K b) := by
  exact Quotient.inductionOn₂ a b (fun a b => Quotient.sound (conjugate_mul G J a b))

end Concise.NativeJointOperatorReflectionQuotient
