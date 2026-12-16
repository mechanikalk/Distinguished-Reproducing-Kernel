import NativeTranslationDraw

/-! Build the scalar operations with two motion graphs. Iteration starts
at the marked origin and advances the exponent by the unit motion. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def MotionMinus (Q : X → X → Prop) (e f o x y z : X) :=
  ShiftAdd Q e f o y z x

def MotionPower (Q : X → X → Prop) (e f o x y z : X) :=
  CentreMul Q e f o x e x ∧ ∀ R : X → X → Prop, R o e →
    (∀ j k a b, R j a → ShiftAdd Q e f o j e k → CentreMul Q e f o a x b → R k b) → R y z

def MotionBit (Q : X → X → Prop) (e f o x : X) := CentreMul Q e f o x x x

def MotionBoth (Q : X → X → Prop) (e f o x y z : X) :=
  MotionBit Q e f o x ∧ MotionBit Q e f o y ∧ CentreMul Q e f o x y z

def MotionEither (Q : X → X → Prop) (e f o x y z : X) :=
  MotionBit Q e f o x ∧ MotionBit Q e f o y ∧
    ∃ a b, ShiftAdd Q e f o x y a ∧ CentreMul Q e f o x y b ∧ MotionMinus Q e f o a b z

structure MotionArithmetic (Q : X → X → Prop) (e f o : X) (A : X → X → X → Prop) : Prop where
  plus : Agree (Flow.Evaluate A Projective.plus) (ShiftAdd Q e f o)
  minus : Agree (Flow.Evaluate A Projective.minus) (MotionMinus Q e f o)
  times : Agree (Flow.Evaluate A Projective.times) (CentreMul Q e f o)
  powers : Agree (Flow.Evaluate A Projective.exponent) (MotionPower Q e f o)
  both : Agree (Flow.Evaluate A Projective.both) (MotionBoth Q e f o)
  either : Agree (Flow.Evaluate A Projective.either) (MotionEither Q e f o)
  inverse : ∀ x y, Flow.Invert A x y ↔ CentreMul Q e f o x y e

variable (p : Spine Q e f o)
include p

theorem motion_product (x y z : X) : CentreMul Q e f o x y z ↔ Times Q e f x y z :=
  (centre_mul p x y z).trans (p.incidence.projective_times p.moves x y z)

theorem motion_inverse (rx : Radial Q e x) (nx : ¬ Origin Q x) :
    ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧ CentreMul Q e f o x y e ∧ CentreMul Q e f o y x e ∧
      ∀ z, CentreMul Q e f o x z e ∨ CentreMul Q e f o z x e → z=y := by
  obtain ⟨y,r,n,h,k,d⟩ := p.two_sided_inverse rx nx
  exact ⟨y,r,n,(motion_product p x y e).mpr h,(motion_product p y x e).mpr k,
    fun z g => d z (g.imp (motion_product p x z e).mp (motion_product p z x e).mp)⟩

theorem motion_minus (x y z : X) : MotionMinus Q e f o x y z ↔ Projective.minus Q e x y z :=
  shift_add p y z x

theorem motion_power (x y z : X) :
    MotionPower Q e f o x y z ↔ Projective.exponent Q e x y z := by
  constructor
  · intro g
    exact ⟨((centre_mul p x e x).mp g.1).1,fun R init step => g.2 R (init o p.origin)
      fun j k a b prev inc mul =>
        step j k a b prev ((shift_add p j e k).mp inc) ((centre_mul p a x b).mp mul)⟩
  intro g
  exact ⟨(motion_product p x e x).mpr (p.unit_right g.1),fun R init step =>
    g.2 R (fun _ h => (p.pin h).symm ▸ init) fun j k a b prev inc mul =>
      step j k a b prev ((shift_add p j e k).mpr inc) ((centre_mul p a x b).mpr mul)⟩

theorem motion_bit (x : X) : MotionBit Q e f o x ↔ Projective.bit Q e x :=
  centre_mul p x x x

theorem motion_bit_cases (x : X) : MotionBit Q e f o x ↔ x=o ∨ x=e := by
  constructor
  · intro h
    have t := (motion_product p x x x).mp h
    have r := (product_axes t).1
    rcases p.split r with z|n
    · exact .inl (p.pin z)
    exact .inr (cancel_factor p.incidence.rays n t (p.unit_right r))
  rintro (rfl|rfl)
  · exact (motion_product p _ _ _).mpr (p.times_zero_right (zero_axis p.origin))
  exact (motion_product p _ _ _).mpr (p.unit_right (.inl rfl))

theorem motion_both (x y z : X) : MotionBoth Q e f o x y z ↔ Projective.both Q e x y z :=
  and_congr (motion_bit p x) (and_congr (motion_bit p y) (centre_mul p x y z))

theorem motion_either (x y z : X) : MotionEither Q e f o x y z ↔ Projective.either Q e x y z :=
  and_congr (motion_bit p x) (and_congr (motion_bit p y)
    (exists_congr fun a => exists_congr fun b => and_congr (shift_add p x y a)
      (and_congr (centre_mul p x y b) (motion_minus p a b z))))

theorem motion_arithmetic (h : Flow.Arithmetic Q e A) : MotionArithmetic Q e f o A :=
  ⟨fun x y z => (h.plus x y z).trans (shift_add p x y z).symm,
   fun x y z => (h.minus x y z).trans (motion_minus p x y z).symm,
   fun x y z => (h.times x y z).trans (centre_mul p x y z).symm,
   fun x y z => (h.powers x y z).trans (motion_power p x y z).symm,
   fun x y z => (h.both x y z).trans (motion_both p x y z).symm,
   fun x y z => (h.either x y z).trans (motion_either p x y z).symm,
   fun x y => (h.inverse x y).trans (centre_mul p x y e).symm⟩

#print axioms MotionMinus
#print axioms MotionPower
#print axioms MotionBit
#print axioms MotionBoth
#print axioms MotionEither
#print axioms MotionArithmetic
#print axioms motion_product
#print axioms motion_inverse
#print axioms motion_minus
#print axioms motion_power
#print axioms motion_bit
#print axioms motion_bit_cases
#print axioms motion_both
#print axioms motion_either
#print axioms motion_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
