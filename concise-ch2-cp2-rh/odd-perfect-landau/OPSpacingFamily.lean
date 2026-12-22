import OPSpacingTriangle

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- Measurements available from the same family of marks. The input
    and distance tests in OPSpacingAt, OPSpacingPair and
    OPSpacingTriangle can be made before reading the cofactor. -/
def OPSpacingFamily (Q : X → X → Prop) (e o d b : X) (S : X → Prop) (q : X) : Prop :=
  (∃ h r s, OPSpacingPair Q e o d b S h r s) ∧
  (∃ h k r s, OPSpacingTriangle Q e o d b S h k r s) ∧
  (∀ h r s, OPSpacingPair Q e o d b S h r s →
    CountGCD Q e o r s q ∧ (CountCoprime Q e o r s ↔ SameRow Q q e) ∧
      (CountPrime Q e o s ↔ SameRow Q q e)) ∧
  (∀ h k r s, OPSpacingTriangle Q e o d b S h k r s →
    CountGCD Q e o r s q ∧ (CountCoprime Q e o r s ↔ SameRow Q q e)) ∧
  ∀ x n, OPSpacingAt Q e o d b S x n → (CountPrime Q e o n ↔ SameRow Q q e)

/-- The group has two independent ways to read the hit index.
    Both determine primality throughout the group. -/
theorem op_spacing_family {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hb : rc_count Q e o b) (hq : rc_count Q e o q)
    (prod : OPRowProduct Q e o S t g) (dt : Smaller Q e o d t)
    (all : ∀ p, S p → OPNestRead Q e o d b p q) :
    OPSpacingFamily Q e o d b S q := by
  have et := op_limit_strict w (count_one w) (op_row_counts w prod).1 ⟨e,count_one w,two⟩ dt
  refine ⟨op_spacing_exists w two prod et all,op_spacing_triangle_exists w two prod dt all,
    fun _ _ _ => op_spacing_read w two hb hq all,fun _ _ _ _ => op_spacing_triangle_read w two hq all,?_⟩
  intro x n hit
  have nx : ¬ SameRow Q x o := fun xo => read_no_back w hit.2.1
    ⟨b,hb,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  obtain ⟨a,p,xx,ae,hp,xp,pq⟩ := op_spacing_at w two all hit
  exact (op_large w hit.1 nx xx ae hp xp hq pq).2.2.2

#print axioms OPSpacingFamily
#print axioms op_spacing_family
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
