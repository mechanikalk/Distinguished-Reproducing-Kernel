import RHMatrixSquare
import RHMatrixConverse

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g h : X}

/-- Columns starts at (1,1) and (0,1). Subtracting the second
    column gives the image of (1,0) in ordinary flux coordinates. -/
theorem flux_matrix (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rh : Aligned Q e h) (rv : Aligned Q e v) (rg : Aligned Q e g)
    (area : Area Q e o u h v g d) :
    ∃ x y, Aligned Q e x ∧ Aligned Q e y ∧ IntrinsicSum Q x v u ∧ IntrinsicSum Q y g h ∧
      Area Q e o x y v g d ∧ ∀ t, Diagonal Q u v g t ↔ IntrinsicSum Q x g t := by
  have group := an_group w
  obtain ⟨x,vx⟩ := group.reversible.onto v u
  obtain ⟨y,gy⟩ := group.reversible.onto g h
  have rx := az_diff_axis w rv ru vx
  have ry := az_diff_axis w rg rh gy
  have xv := an_swap w vx
  refine ⟨x,y,rx,ry,xv,an_swap w gy,?_,?_⟩
  · obtain ⟨_,_,ug,vh,old⟩ := area
    obtain ⟨a,xg,_⟩ := am_total w rx g
    obtain ⟨b,vy,_⟩ := am_total w rv y
    obtain ⟨_,vg,_⟩ := am_total w rv g
    exact ⟨a,b,xg,vy,an_swap w (az_difference w old
      (ad_right w group vx vg xg ug) (ag_distrib w gy vg vy vh))⟩
  intro t
  constructor
  · rintro ⟨c,cg,tc⟩
    obtain ⟨j,xg⟩ := group.reversible.toProbeSum.total x g
    have jc := defect_assoc w xg (an_swap w cg) xv
    exact (ag_rows w am_refl am_refl (group.cancel (an_swap w jc) (an_swap w tc) am_refl)).mp xg
  intro xg
  obtain ⟨c,gc⟩ := group.reversible.onto g v
  exact ⟨c,an_swap w gc,defect_assoc w xg gc xv⟩

/-- On a nonzero determinant, the scalar-square condition is equivalent
    to zero trace. It suffices to test both basis vectors for the reverse. -/
theorem matrix_square_iff (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rh : Aligned Q e h) (rv : Aligned Q e v) (rg : Aligned Q e g)
    (live : ¬ SameRow Q d o) (area : Area Q e o u h v g d) (neg : IntrinsicSum Q d t o) :
    IntrinsicSum Q u g o ↔
    ∀ a b x y p q, MatrixPair Q e o u h v g a b x y →
      am_mul Q e o t a p → am_mul Q e o t b q → MatrixPair Q e o u h v g x y p q := by
  constructor
  · exact fun diag _ _ _ _ _ _ => matrix_square w ru rh rv rg diag area neg
  intro sq
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨_,_,ug,vh,old⟩ := id area
  have rd := az_diff_axis w (am_closed w vh rh) (am_closed w ug rg) old
  have rt := az_diff_axis w rd (am_null w) neg
  have one : MatrixPair Q e o u h v g e o u h :=
    ⟨⟨u,o,am_one_left,am_zero_left,(zero u).2⟩,⟨h,o,am_one_left,am_zero_left,(zero h).2⟩⟩
  have two : MatrixPair Q e o u h v g o e v g :=
    ⟨⟨o,v,am_zero_left,am_one_left,(zero v).1⟩,⟨o,g,am_zero_left,am_one_left,(zero g).1⟩⟩
  exact matrix_converse w ru rh rv rg live area neg
    (sq _ _ _ _ _ _ one (am_one_right w rt) (am_zero_right w rt))
    (sq _ _ _ _ _ _ two (am_zero_right w rt) (am_one_right w rt))

#print axioms flux_matrix
#print axioms matrix_square_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
