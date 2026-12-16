import NativeFactorsSample

/-! Measurements and arithmetic on the marked plane before the returned table selects commutative multiplication. -/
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

structure PlaneArithmetic (Q : X → X → Prop) (e f o : X) : Prop where
  compact : ∀ x y q t, RowMeasure Q e f o x y q t ↔ Projective.metric Q e true x y q t
  opposite : ∀ x y q t, OppositeMeasure Q e f o x y q t ↔ Projective.metric Q e false x y q t
  values : ∀ x y, ∃ q t, RowMeasure Q e f o x y q t ∧ PointShift Q o t q e ∧
    ∀ u v, RowMeasure Q e f o x y u v → u=q ∧ v=t
  domain : ∀ x y, (∃ q t, OppositeMeasure Q e f o x y q t) ↔ FreePair Q x y
  single : ∀ x y q t u v, OppositeMeasure Q e f o x y q t →
    OppositeMeasure Q e f o x y u v → q=u ∧ t=v
  plus : Agree (FactorPlus Q e f o) (ShiftAdd Q e f o)
  minus : Agree (FactorMinus Q e f o) (MotionMinus Q e f o)
  times : Agree (FactorTimes Q e f o) (Times Q e f)
  powers : Agree (FactorPower Q e f o) (MotionPower Q e f o)
  bits : ∀ x, FactorBit Q e f o x ↔ x=o ∨ x=e
  both : Agree (FactorBoth Q e f o) (MotionBoth Q e f o)
  either : Agree (FactorEither Q e f o) (MotionEither Q e f o)
  inverse : ∀ x, Radial Q e x → ¬ Origin Q x →
    ∃ y, Radial Q e y ∧ ¬ Origin Q y ∧ FactorTimes Q e f o x y e ∧ FactorTimes Q e f o y x e ∧
      ∀ z, FactorTimes Q e f o x z e ∨ FactorTimes Q e f o z x e → z=y

theorem FactorGeometry.arithmetic (h : FactorGeometry Q e f o) : PlaneArithmetic Q e f o :=
  let g := h.sample
  ⟨rows_projective g,opposite_measure g,row_values g,opposite_values g,
    fun _ _ _ _ _ _ => opposite_unique g,factor_plus g,factor_minus g,
    factor_times g,factor_power g,factor_bits g,factor_both g,factor_either g,
    fun _ => factor_inverse g⟩

theorem AdmitsLift.retained (h : AdmitsLift K e f o) (k : Subtable (Regrow K) K) :
    Reconstructs (Touches K o) e f o (Regrow K) :=
  h.completed (b:=e) (j:=o) (fun x z t => h.1 x z (k o x z t))

theorem AdmitsLift.complete_row (h : AdmitsLift K e f o) (k : RowBound (Regrow K) b j)
    (v : RowGraph (Touches K o) e f o A) :
    RowArithmetic (Touches K o) e f o (Regrow K) A :=
  (h.completed k).from_graph v

#print axioms PlaneArithmetic
#print axioms FactorGeometry.arithmetic
#print axioms AdmitsLift.retained
#print axioms AdmitsLift.complete_row
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
