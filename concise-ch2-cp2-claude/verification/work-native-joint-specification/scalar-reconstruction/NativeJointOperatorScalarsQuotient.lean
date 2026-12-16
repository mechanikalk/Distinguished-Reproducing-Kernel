import NativeJointOperatorScalarsCore
set_option genInjectivity false

/-! The actual quotient scalar carrier. Operations and all commutative-ring
laws descend from proved equalities of generated point actions. This file uses
Lean's quotient/extensionality principles explicitly; the presentation core
is separate. No field, complex numbers, scalar inverse or conjugation is added. -/
namespace Concise.NativeJointOperatorScalarsQuotient
open NativeJointOperatorScalarsCore
universe u
variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G)

def Scalar := Quotient (ScalarWord.actionSetoid G J)
def ofWord (a : ScalarWord) : Scalar G J := Quotient.mk _ a

def zero : Scalar G J := ofWord G J .zero
def one : Scalar G J := ofWord G J .one
def imag : Scalar G J := ofWord G J .imag

def neg : Scalar G J → Scalar G J := Quotient.lift
  (fun a => ofWord G J (.neg a))
  (fun _ _ h => Quotient.sound (ScalarWord.neg_respects G J h))

def add : Scalar G J → Scalar G J → Scalar G J := Quotient.lift₂
  (fun a b => ofWord G J (.add a b))
  (fun _ _ _ _ h k => Quotient.sound (ScalarWord.add_respects G J h k))

def mul : Scalar G J → Scalar G J → Scalar G J := Quotient.lift₂
  (fun a b => ofWord G J (.mul a b))
  (fun _ _ _ _ h k => Quotient.sound (ScalarWord.mul_respects G J h k))

def act : Scalar G J → Point → Point := Quotient.lift (ScalarWord.act G J)
  (fun _ _ h => funext h)

theorem act_ofWord (a : ScalarWord) (x : Point) : act G J (ofWord G J a) x = ScalarWord.act G J a x := rfl

theorem action_faithful (a b : Scalar G J) (h : ∀ x, act G J a x = act G J b x) : a = b := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b => exact Quotient.sound h

theorem add_assoc (a b c : Scalar G J) : add G J (add G J a b) c = add G J a (add G J b c) := by
  exact Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound (ScalarWord.add_assoc G J a b c))

theorem add_comm (a b : Scalar G J) : add G J a b = add G J b a := by
  exact Quotient.inductionOn₂ a b (fun a b => Quotient.sound (ScalarWord.add_comm G J a b))

theorem zero_add (a : Scalar G J) : add G J (zero G J) a = a := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (ScalarWord.zero_add G J a))

theorem add_zero (a : Scalar G J) : add G J a (zero G J) = a := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (ScalarWord.add_zero G J a))

theorem neg_add (a : Scalar G J) : add G J (neg G J a) a = zero G J := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (ScalarWord.neg_add G J a))

theorem add_neg (a : Scalar G J) : add G J a (neg G J a) = zero G J := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (ScalarWord.add_neg G J a))

theorem mul_assoc (a b c : Scalar G J) : mul G J (mul G J a b) c = mul G J a (mul G J b c) := by
  exact Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound (ScalarWord.mul_assoc G J a b c))

theorem mul_comm (a b : Scalar G J) : mul G J a b = mul G J b a := by
  exact Quotient.inductionOn₂ a b (fun a b => Quotient.sound (ScalarWord.mul_comm G J a b))

theorem one_mul (a : Scalar G J) : mul G J (one G J) a = a := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (ScalarWord.one_mul G J a))

theorem mul_one (a : Scalar G J) : mul G J a (one G J) = a := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (ScalarWord.mul_one G J a))

theorem zero_mul (a : Scalar G J) : mul G J (zero G J) a = zero G J := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (ScalarWord.zero_mul G J a))

theorem mul_zero (a : Scalar G J) : mul G J a (zero G J) = zero G J := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (ScalarWord.mul_zero G J a))

theorem mul_add (a b c : Scalar G J) : mul G J a (add G J b c) = add G J (mul G J a b) (mul G J a c) := by
  exact Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound (ScalarWord.mul_add G J a b c))

theorem add_mul (a b c : Scalar G J) : mul G J (add G J a b) c = add G J (mul G J a c) (mul G J b c) := by
  exact Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound (ScalarWord.add_mul G J a b c))

theorem imag_square : mul G J (imag G J) (imag G J) = neg G J (one G J) :=
  Quotient.sound (ScalarWord.imag_square G J)

theorem imag_inverse : mul G J (imag G J) (neg G J (imag G J)) = one G J :=
  Quotient.sound (ScalarWord.imag_inverse G J)

theorem exists_square_neg_one : ∃ a : Scalar G J, mul G J a a = neg G J (one G J) :=
  ⟨imag G J, imag_square G J⟩

theorem zero_ne_one (w : Point) (hw : w ≠ G.zero) : zero G J ≠ one G J :=
  fun h => ScalarWord.zero_ne_one G J w hw (Quotient.exact h)

theorem imag_ne_zero (w : Point) (hw : w ≠ G.zero) : imag G J ≠ zero G J :=
  fun h => ScalarWord.imag_ne_zero G J w hw (Quotient.exact h)

end Concise.NativeJointOperatorScalarsQuotient
