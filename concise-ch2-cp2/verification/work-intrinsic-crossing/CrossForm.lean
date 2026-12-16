import CrossProduct

/- Read conjugation from polar incidence on the first radial.
   The two grid coordinates then give the pairing and both signed
   forms using only crossing products and crossing sums. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

def CrossStar (Q : X → X → Prop) (e f x y : X) :=
  Radial Q e x ∧ Radial Q e y ∧ ∀ w, Radial Q e w →
    (Q w x ↔ ∃ c, CrossMul Q e f w y c ∧ ∃ o, Origin Q o ∧ CrossAdd Q e f e c o)

def CrossPair (Q : X → X → Prop) (e f x y z : X) :=
  ∃ a b c d u v r t, Grid Q e f a b x ∧ Grid Q e f c d y ∧
    CrossStar Q e f c u ∧ CrossStar Q e f d v ∧
    CrossMul Q e f a u r ∧ CrossMul Q e f b v t ∧ CrossAdd Q e f r t z

def CrossForm (Q : X → X → Prop) (e f : X) (sign : Bool) (x y z : X) :=
  ∃ b, CrossPair Q e f x y b ∧
    (if sign then CrossAdd Q e f e b z else CrossAdd Q e f b z e)

theorem cross_star_iff (h : Three Q e f i) (sw : Sweep Q e) :
    CrossStar Q e f x y ↔ Conjugate Q e f x y := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun w => imp_congr Iff.rfl ?_))
  have test : (∃ c, CrossMul Q e f w y c ∧ ∃ o, Origin Q o ∧ CrossAdd Q e f e c o) ↔
      (∃ c, Times Q e f w y c ∧ Opposite Q e f e c) :=
    exists_congr fun _ => and_congr (cross_mul_iff h sw)
      (exists_congr fun _ => and_congr Iff.rfl (cross_add_iff h sw))
  exact ⟨fun t => t.trans test,fun t => t.trans test.symm⟩

theorem cross_pair_iff (h : Three Q e f i) (sw : Sweep Q e) :
    CrossPair Q e f x y z ↔ Pairing Q e f x y z :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr (cross_star_iff h sw) (and_congr (cross_star_iff h sw)
        (and_congr (cross_mul_iff h sw) (and_congr (cross_mul_iff h sw) (cross_add_iff h sw))))))

theorem cross_form_iff (h : Three Q e f i) (sw : Sweep Q e) {sign : Bool} :
    CrossForm Q e f sign x y z ↔ NativeIncidenceDiagram.SignedForm Q e f sign x y z := by
  refine exists_congr fun _ => and_congr (cross_pair_iff h sw) ?_
  cases sign <;> exact cross_add_iff h sw

#print axioms CrossStar
#print axioms CrossPair
#print axioms CrossForm
#print axioms cross_star_iff
#print axioms cross_pair_iff
#print axioms cross_form_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
