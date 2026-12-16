import NativeShearDirect

/-! Perpendicular columns give products. Two choices of the comparison
column give addition and subtraction. Iteration and gates use these
generated graphs on the point carrier. -/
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

def Rectangle (Q : X → X → Prop) (e f x y z : X) :=
  ∃ o u v, Origin Q o ∧ Grid Q e f x o u ∧ Grid Q e f o y v ∧ GeneratedPair Q e f u v z

def ColumnSum (Q : X → X → Prop) (e f x y z : X) :=
  ∃ n u v, Q n e ∧ Grid Q e f x y u ∧ Grid Q e f n e v ∧ GeneratedPair Q e f u v z

def ColumnDifference (Q : X → X → Prop) (e f x y z : X) :=
  ∃ u v, Grid Q e f x y u ∧ Grid Q e f e e v ∧ GeneratedPair Q e f u v z

def ColumnInverse (Q : X → X → Prop) (e f x y : X) := Rectangle Q e f x y e

def ColumnBit (Q : X → X → Prop) (e f x : X) := Rectangle Q e f x x x

def ColumnBoth (Q : X → X → Prop) (e f x y z : X) :=
  ColumnBit Q e f x ∧ ColumnBit Q e f y ∧ Rectangle Q e f x y z

def ColumnEither (Q : X → X → Prop) (e f x y z : X) :=
  ColumnBit Q e f x ∧ ColumnBit Q e f y ∧
    ∃ a b, ColumnSum Q e f x y a ∧ Rectangle Q e f x y b ∧ ColumnDifference Q e f a b z

def ColumnPower (Q : X → X → Prop) (e f x y z : X) :=
  Radial Q e x ∧ ∀ R : X → X → Prop, (∀ o, Origin Q o → R o e) →
    (∀ j k a b, R j a → ColumnSum Q e f j e k → Rectangle Q e f a x b → R k b) → R y z

structure ColumnArithmetic (Q : X → X → Prop) (e f : X) (A : X → X → X → Prop) : Prop where
  plus : Agree (Flow.Evaluate A Projective.plus) (ColumnSum Q e f)
  minus : Agree (Flow.Evaluate A Projective.minus) (ColumnDifference Q e f)
  times : Agree (Flow.Evaluate A Projective.times) (Rectangle Q e f)
  powers : Agree (Flow.Evaluate A Projective.exponent) (ColumnPower Q e f)
  both : Agree (Flow.Evaluate A Projective.both) (ColumnBoth Q e f)
  either : Agree (Flow.Evaluate A Projective.either) (ColumnEither Q e f)
  inverse : ∀ x y, Flow.Invert A x y ↔ ColumnInverse Q e f x y

variable (s : Start Q e f o)
include s

theorem rectangle_iff (x y z : X) : Rectangle Q e f x y z ↔ AreaProduct Q e f x y z :=
  exists_congr fun _ => exists_congr fun u => exists_congr fun v =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (generated_area s.1.spine s.2.1 u v z)))

theorem column_sum_iff (x y z : X) : ColumnSum Q e f x y z ↔ AreaSum Q e f x y z :=
  exists_congr fun _ => exists_congr fun u => exists_congr fun v =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (generated_area s.1.spine s.2.1 u v z)))

theorem column_difference_iff (x y z : X) :
    ColumnDifference Q e f x y z ↔ AreaDifference Q e f x y z :=
  exists_congr fun u => exists_congr fun v => and_congr Iff.rfl
    (and_congr Iff.rfl (generated_area s.1.spine s.2.1 u v z))

theorem column_inverse_iff (x y : X) : ColumnInverse Q e f x y ↔ AreaInverse Q e f x y :=
  rectangle_iff s x y e

theorem column_bit_iff (x : X) : ColumnBit Q e f x ↔ AreaBit Q e f x :=
  rectangle_iff s x x x

theorem column_both_iff (x y z : X) : ColumnBoth Q e f x y z ↔ AreaBoth Q e f x y z :=
  and_congr (column_bit_iff s x) (and_congr (column_bit_iff s y) (rectangle_iff s x y z))

theorem column_either_iff (x y z : X) : ColumnEither Q e f x y z ↔ AreaEither Q e f x y z :=
  and_congr (column_bit_iff s x) (and_congr (column_bit_iff s y)
    (exists_congr fun a => exists_congr fun b => and_congr (column_sum_iff s x y a)
      (and_congr (rectangle_iff s x y b) (column_difference_iff s a b z))))

theorem column_power_iff (x y z : X) : ColumnPower Q e f x y z ↔ AreaPower Q e f x y z := by
  constructor
  · exact fun g => ⟨g.1,fun R init step => g.2 R init fun j k a b prev inc mul =>
      step j k a b prev ((column_sum_iff s j e k).mp inc) ((rectangle_iff s a x b).mp mul)⟩
  · exact fun g => ⟨g.1,fun R init step => g.2 R init fun j k a b prev inc mul =>
      step j k a b prev ((column_sum_iff s j e k).mpr inc) ((rectangle_iff s a x b).mpr mul)⟩

theorem column_arithmetic (h : Flow.Arithmetic Q e A) : ColumnArithmetic Q e f A := by
  have v := direct_area_arithmetic s.1.spine s.from_contact h
  exact ⟨fun x y z => (v.plus x y z).trans (column_sum_iff s x y z).symm,
    fun x y z => (v.minus x y z).trans (column_difference_iff s x y z).symm,
    fun x y z => (v.times x y z).trans (rectangle_iff s x y z).symm,
    fun x y z => (v.powers x y z).trans (column_power_iff s x y z).symm,
    fun x y z => (v.both x y z).trans (column_both_iff s x y z).symm,
    fun x y z => (v.either x y z).trans (column_either_iff s x y z).symm,
    fun x y => (v.inverse x y).trans (column_inverse_iff s x y).symm⟩

#print axioms Rectangle
#print axioms ColumnSum
#print axioms ColumnDifference
#print axioms ColumnInverse
#print axioms ColumnBit
#print axioms ColumnBoth
#print axioms ColumnEither
#print axioms ColumnPower
#print axioms ColumnArithmetic
#print axioms rectangle_iff
#print axioms column_sum_iff
#print axioms column_difference_iff
#print axioms column_inverse_iff
#print axioms column_bit_iff
#print axioms column_both_iff
#print axioms column_either_iff
#print axioms column_power_iff
#print axioms column_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
