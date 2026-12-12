import NativeJointIncidenceOperatorCore
import NativeJointOperatorScalarsQuotient
set_option genInjectivity false

/-! Equality of generated point actions gives the extended scalar carrier.
The previous ring embeds faithfully; the new halving generator inverts two.
This claims neither inverses for every nonzero scalar nor native membership. -/
namespace Concise.NativeJointIncidenceOperatorQuotient
open NativeJointOperatorScalarsCore NativeJointIncidenceOperatorCore
universe u
variable {Point : Type u} (G : PointGroup Point) (J : QuarterTurn G) (H : Halving G J)

def Scalar := Quotient (Word.actionSetoid G J H)
def ofWord (a : Word) : Scalar G J H := Quotient.mk _ a

def zero : Scalar G J H := ofWord G J H .zero
def one : Scalar G J H := ofWord G J H .one
def imag : Scalar G J H := ofWord G J H .imag
def half : Scalar G J H := ofWord G J H .half

def neg : Scalar G J H → Scalar G J H := Quotient.lift
  (fun a => ofWord G J H (.neg a))
  (fun _ _ h => Quotient.sound (Word.neg_respects G J H h))

def add : Scalar G J H → Scalar G J H → Scalar G J H := Quotient.lift₂
  (fun a b => ofWord G J H (.add a b))
  (fun _ _ _ _ h k => Quotient.sound (Word.add_respects G J H h k))

def mul : Scalar G J H → Scalar G J H → Scalar G J H := Quotient.lift₂
  (fun a b => ofWord G J H (.mul a b))
  (fun _ _ _ _ h k => Quotient.sound (Word.mul_respects G J H h k))

def act : Scalar G J H → Point → Point := Quotient.lift (Word.act G J H)
  (fun _ _ h => funext h)

theorem act_ofWord (a : Word) (x : Point) : act G J H (ofWord G J H a) x = Word.act G J H a x := rfl

theorem action_faithful (a b : Scalar G J H) (h : ∀ x, act G J H a x = act G J H b x) : a = b := by
  induction a using Quotient.inductionOn with
  | h a =>
    induction b using Quotient.inductionOn with
    | h b => exact Quotient.sound h

theorem add_assoc (a b c : Scalar G J H) : add G J H (add G J H a b) c = add G J H a (add G J H b c) := by
  exact Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound (Word.add_assoc G J H a b c))

theorem add_comm (a b : Scalar G J H) : add G J H a b = add G J H b a := by
  exact Quotient.inductionOn₂ a b (fun a b => Quotient.sound (Word.add_comm G J H a b))

theorem zero_add (a : Scalar G J H) : add G J H (zero G J H) a = a := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (Word.zero_add G J H a))

theorem add_zero (a : Scalar G J H) : add G J H a (zero G J H) = a := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (Word.add_zero G J H a))

theorem neg_add (a : Scalar G J H) : add G J H (neg G J H a) a = zero G J H := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (Word.neg_add G J H a))

theorem add_neg (a : Scalar G J H) : add G J H a (neg G J H a) = zero G J H := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (Word.add_neg G J H a))

theorem mul_assoc (a b c : Scalar G J H) : mul G J H (mul G J H a b) c = mul G J H a (mul G J H b c) := by
  exact Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound (Word.mul_assoc G J H a b c))

theorem mul_comm (a b : Scalar G J H) : mul G J H a b = mul G J H b a := by
  exact Quotient.inductionOn₂ a b (fun a b => Quotient.sound (Word.mul_comm G J H a b))

theorem one_mul (a : Scalar G J H) : mul G J H (one G J H) a = a := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (Word.one_mul G J H a))

theorem mul_one (a : Scalar G J H) : mul G J H a (one G J H) = a := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (Word.mul_one G J H a))

theorem zero_mul (a : Scalar G J H) : mul G J H (zero G J H) a = zero G J H := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (Word.zero_mul G J H a))

theorem mul_zero (a : Scalar G J H) : mul G J H a (zero G J H) = zero G J H := by
  exact Quotient.inductionOn a (fun a => Quotient.sound (Word.mul_zero G J H a))

theorem mul_add (a b c : Scalar G J H) : mul G J H a (add G J H b c) = add G J H (mul G J H a b) (mul G J H a c) := by
  exact Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound (Word.mul_add G J H a b c))

theorem add_mul (a b c : Scalar G J H) : mul G J H (add G J H a b) c = add G J H (mul G J H a c) (mul G J H b c) := by
  exact Quotient.inductionOn₃ a b c (fun a b c => Quotient.sound (Word.add_mul G J H a b c))

theorem imag_square : mul G J H (imag G J H) (imag G J H) = neg G J H (one G J H) :=
  Quotient.sound (Word.imag_square G J H)

theorem imag_inverse : mul G J H (imag G J H) (neg G J H (imag G J H)) = one G J H :=
  Quotient.sound (Word.imag_inverse G J H)

theorem exists_square_neg_one : ∃ a : Scalar G J H, mul G J H a a = neg G J H (one G J H) :=
  ⟨imag G J H, imag_square G J H⟩

theorem zero_ne_one (w : Point) (hw : w ≠ G.zero) : zero G J H ≠ one G J H :=
  fun h => Word.zero_ne_one G J H w hw (Quotient.exact h)

theorem imag_ne_zero (w : Point) (hw : w ≠ G.zero) : imag G J H ≠ zero G J H :=
  fun h => Word.imag_ne_zero G J H w hw (Quotient.exact h)


theorem two_mul_half : mul G J H (add G J H (one G J H) (one G J H)) (half G J H) = one G J H :=
  Quotient.sound (Word.two_mul_half G J H)

theorem half_mul_two : mul G J H (half G J H) (add G J H (one G J H) (one G J H)) = one G J H :=
  Quotient.sound (Word.half_mul_two G J H)

def embed : NativeJointOperatorScalarsQuotient.Scalar G J → Scalar G J H :=
  Quotient.lift (fun a => ofWord G J H (Word.embed a))
    (fun _ _ h => Quotient.sound (Word.embed_respects G J H h))

theorem embed_action (a : NativeJointOperatorScalarsQuotient.Scalar G J) (x : Point) :
    act G J H (embed G J H a) x = NativeJointOperatorScalarsQuotient.act G J a x := by
  exact Quotient.inductionOn a (fun a => Word.embed_action G J H a x)

theorem embed_injective (a b : NativeJointOperatorScalarsQuotient.Scalar G J)
    (h : embed G J H a = embed G J H b) : a = b := by
  apply NativeJointOperatorScalarsQuotient.action_faithful G J
  intro x
  exact (embed_action G J H a x).symm.trans
    ((congrArg (fun q => act G J H q x) h).trans (embed_action G J H b x))

theorem embed_zero : embed G J H (NativeJointOperatorScalarsQuotient.zero G J) = zero G J H := rfl
theorem embed_one : embed G J H (NativeJointOperatorScalarsQuotient.one G J) = one G J H := rfl
theorem embed_imag : embed G J H (NativeJointOperatorScalarsQuotient.imag G J) = imag G J H := rfl
theorem embed_neg (a : NativeJointOperatorScalarsQuotient.Scalar G J) :
    embed G J H (NativeJointOperatorScalarsQuotient.neg G J a) = neg G J H (embed G J H a) := by
  exact Quotient.inductionOn a (fun _ => rfl)
theorem embed_add (a b : NativeJointOperatorScalarsQuotient.Scalar G J) :
    embed G J H (NativeJointOperatorScalarsQuotient.add G J a b) = add G J H (embed G J H a) (embed G J H b) := by
  exact Quotient.inductionOn₂ a b (fun _ _ => rfl)
theorem embed_mul (a b : NativeJointOperatorScalarsQuotient.Scalar G J) :
    embed G J H (NativeJointOperatorScalarsQuotient.mul G J a b) = mul G J H (embed G J H a) (embed G J H b) := by
  exact Quotient.inductionOn₂ a b (fun _ _ => rfl)

end Concise.NativeJointIncidenceOperatorQuotient
