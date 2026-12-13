import NativeRechartSum

/-! Complete the arithmetic of row factors. Powers use closure under the successor step and the bits are the multiplicative idempotents. -/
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

def FactorMinus (Q : X → X → Prop) (e f o x y z : X) :=
  FactorPlus Q e f o y z x

def FactorPower (Q : X → X → Prop) (e f o x y z : X) :=
  FactorTimes Q e f o x e x ∧ ∀ R : X → X → Prop, R o e →
    (∀ j k a b, R j a → FactorPlus Q e f o j e k → FactorTimes Q e f o a x b → R k b) → R y z

def FactorBit (Q : X → X → Prop) (e f o x : X) := FactorTimes Q e f o x x x

def FactorBoth (Q : X → X → Prop) (e f o x y z : X) :=
  FactorBit Q e f o x ∧ FactorBit Q e f o y ∧ FactorTimes Q e f o x y z

def FactorEither (Q : X → X → Prop) (e f o x y z : X) :=
  FactorBit Q e f o x ∧ FactorBit Q e f o y ∧
    ∃ a b, FactorPlus Q e f o x y a ∧ FactorTimes Q e f o x y b ∧ FactorMinus Q e f o a b z


variable (h : ChartSample Q e f o)
include h

theorem factor_mul (x y z : X) :
    FactorTimes Q e f o x y z ↔ CentreMul Q e f o x y z :=
  (factor_times h x y z).trans (motion_product h.spine _ _ _).symm

theorem factor_inverse (rx : Radial Q e x) (nx : ¬ Origin Q x) :
    ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧ FactorTimes Q e f o x y e ∧ FactorTimes Q e f o y x e ∧
      ∀ z, FactorTimes Q e f o x z e ∨ FactorTimes Q e f o z x e → z=y := by
  obtain ⟨y,r,n,hy,k,d⟩ := h.spine.two_sided_inverse rx nx
  exact ⟨y,r,n,(factor_times h x y e).mpr hy,(factor_times h y x e).mpr k,
    fun z g => d z (g.imp (factor_times h x z e).mp (factor_times h z x e).mp)⟩


theorem factor_minus (x y z : X) :
    FactorMinus Q e f o x y z ↔ MotionMinus Q e f o x y z := factor_plus h y z x

theorem factor_power (x y z : X) :
    FactorPower Q e f o x y z ↔ MotionPower Q e f o x y z := by
  constructor
  · exact fun g => ⟨(factor_mul h _ _ _).mp g.1,fun R init step =>
      g.2 R init fun _ _ _ _ v a b => step _ _ _ _ v
        ((factor_plus h _ _ _).mp a) ((factor_mul h _ _ _).mp b)⟩
  exact fun g => ⟨(factor_mul h _ _ _).mpr g.1,fun R init step =>
    g.2 R init fun _ _ _ _ v a b => step _ _ _ _ v
      ((factor_plus h _ _ _).mpr a) ((factor_mul h _ _ _).mpr b)⟩

theorem factor_bit (x : X) : FactorBit Q e f o x ↔ MotionBit Q e f o x :=
  factor_mul h x x x

theorem factor_bits (x : X) : FactorBit Q e f o x ↔ x=o ∨ x=e :=
  (factor_bit h x).trans (motion_bit_cases h.spine x)

theorem factor_both (x y z : X) :
    FactorBoth Q e f o x y z ↔ MotionBoth Q e f o x y z :=
  and_congr (factor_bit h x) (and_congr (factor_bit h y) (factor_mul h x y z))

theorem factor_either (x y z : X) :
    FactorEither Q e f o x y z ↔ MotionEither Q e f o x y z :=
  and_congr (factor_bit h x) (and_congr (factor_bit h y)
    (exists_congr fun _ => exists_congr fun _ => and_congr (factor_plus h _ _ _)
      (and_congr (factor_mul h _ _ _) (factor_minus h _ _ _))))

#print axioms FactorMinus
#print axioms FactorPower
#print axioms FactorBit
#print axioms FactorBoth
#print axioms FactorEither
#print axioms factor_mul
#print axioms factor_inverse
#print axioms factor_minus
#print axioms factor_power
#print axioms factor_bit
#print axioms factor_bits
#print axioms factor_both
#print axioms factor_either
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
