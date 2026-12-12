import NativeJointOperatorScalarsCore
set_option genInjectivity false

/-! Conjugation derived from an additive geometric reflection. It is not an
extra scalar operation supplied with laws: its action is K ∘ A ∘ K. The
additional point reflection and its relation to J remain explicit premises. -/
namespace Concise.NativeJointOperatorReflectionCore
open NativeJointOperatorScalarsCore
universe u
variable {Point : Type u}

structure Reflection (G : PointGroup Point) (J : QuarterTurn G) where
  act : Point → Point
  additive : G.Additive act
  involutive : ∀ x, act (act x) = x
  anti_commute : ∀ x, act (J.act x) = G.neg (J.act (act x))

def conjugate : ScalarWord → ScalarWord
  | .zero => .zero
  | .one => .one
  | .imag => .neg .imag
  | .neg a => .neg (conjugate a)
  | .add a b => .add (conjugate a) (conjugate b)
  | .mul a b => .mul (conjugate a) (conjugate b)

variable (G : PointGroup Point) (J : QuarterTurn G) (K : Reflection G J)

theorem conjugate_action (a : ScalarWord) (x : Point) :
    ScalarWord.act G J (conjugate a) x = K.act (ScalarWord.act G J a (K.act x)) := by
  induction a generalizing x with
  | zero => exact (G.additive_zero K.additive).symm
  | one => exact (K.involutive x).symm
  | imag =>
    exact ((K.anti_commute (K.act x)).trans
      (congrArg (fun z => G.neg (J.act z)) (K.involutive x))).symm
  | neg a ih =>
    exact (congrArg G.neg (ih x)).trans (G.additive_neg K.additive _).symm
  | add a b ha hb =>
    exact (congrArgTwo G.add (ha x) (hb x)).trans (K.additive _ _).symm
  | mul a b ha hb =>
    exact (ha _).trans
      (congrArg (fun z => K.act (ScalarWord.act G J a z))
        ((congrArg K.act (hb x)).trans (K.involutive _)))

include K in
theorem conjugate_respects {a b : ScalarWord} (h : ScalarWord.Equivalent G J a b) :
    ScalarWord.Equivalent G J (conjugate a) (conjugate b) := fun x =>
  (conjugate_action G J K a x).trans
    ((congrArg K.act (h (K.act x))).trans (conjugate_action G J K b x).symm)

include K in
theorem conjugate_involutive (a : ScalarWord) :
    ScalarWord.Equivalent G J (conjugate (conjugate a)) a := by
  intro x
  calc
    ScalarWord.act G J (conjugate (conjugate a)) x =
        K.act (ScalarWord.act G J (conjugate a) (K.act x)) := conjugate_action G J K _ _
    _ = K.act (K.act (ScalarWord.act G J a (K.act (K.act x)))) :=
      congrArg K.act (conjugate_action G J K _ _)
    _ = ScalarWord.act G J a (K.act (K.act x)) := K.involutive _
    _ = ScalarWord.act G J a x := congrArg (ScalarWord.act G J a) (K.involutive x)

theorem conjugate_zero : ScalarWord.Equivalent G J (conjugate .zero) .zero := fun _ => rfl
theorem conjugate_one : ScalarWord.Equivalent G J (conjugate .one) .one := fun _ => rfl
theorem conjugate_imag : ScalarWord.Equivalent G J (conjugate .imag) (.neg .imag) := fun _ => rfl
theorem conjugate_neg (a : ScalarWord) :
    ScalarWord.Equivalent G J (conjugate (.neg a)) (.neg (conjugate a)) := fun _ => rfl
theorem conjugate_add (a b : ScalarWord) :
    ScalarWord.Equivalent G J (conjugate (.add a b)) (.add (conjugate a) (conjugate b)) := fun _ => rfl
theorem conjugate_mul (a b : ScalarWord) :
    ScalarWord.Equivalent G J (conjugate (.mul a b)) (.mul (conjugate a) (conjugate b)) := fun _ => rfl

end Concise.NativeJointOperatorReflectionCore
