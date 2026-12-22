import OPGridDistGap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The sum of the two squared digit gaps for the same two indices. -/
def OPGridDist (Q : X → X → Prop) (e o m i j u : X) : Prop :=
  ∃ a b c d x y h g, OPGridPoint Q e o m i a b ∧ OPGridPoint Q e o m j c d ∧
    rc_count Q e o x ∧ rc_count Q e o y ∧ OPGridGap Q a c x ∧ OPGridGap Q b d y ∧
    am_mul Q e o x x h ∧ am_mul Q e o y y g ∧ IntrinsicSum Q h g u

theorem op_grid_dist_exists (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hi : rc_count Q e o i) (hj : rc_count Q e o j) :
    ∃ u, OPGridDist Q e o m i j u := by
  obtain ⟨a,b,left⟩ := op_grid_point_exists w hm nm hi
  obtain ⟨c,d,right⟩ := op_grid_point_exists w hm nm hj
  obtain ⟨x,hx,gapx⟩ := rc_distance w left.1 right.1
  obtain ⟨y,hy,gapy⟩ := rc_distance w left.2.1 right.2.1
  obtain ⟨h,_,xx⟩ := cd_mul w hx hx
  obtain ⟨g,_,yy⟩ := cd_mul w hy hy
  obtain ⟨u,hg⟩ := (an_group w).reversible.toProbeSum.total h g
  exact ⟨u,a,b,c,d,x,y,h,g,left,right,hx,hy,gapx,gapy,xx,yy,hg⟩

theorem op_grid_dist_move {i' j' : X} (w : rw_marked Q e o f M D P)
    (dist : OPGridDist Q e o m i j u)
    (ii : SameRow Q i i') (jj : SameRow Q j j') (uv : SameRow Q u v) :
    OPGridDist Q e o m i' j' v := by
  obtain ⟨a,b,c,d,x,y,h,g,left,right,hx,hy,gapx,gapy,xx,yy,hg⟩ := dist
  exact ⟨a,b,c,d,x,y,h,g,op_grid_point_move w left ii,op_grid_point_move w right jj,
    hx,hy,gapx,gapy,xx,yy,(ag_rows w am_refl am_refl uv).mp hg⟩

/-- Recover the same gaps at any two names of the endpoints.
    Both divisions agree digit by digit before either gap is used. -/
theorem op_grid_dist_digits {i' j' : X} (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (ii : SameRow Q i i') (jj : SameRow Q j j')
    (dist : OPGridDist Q e o m i j u)
    (left : OPGridPoint Q e o m i' a b) (right : OPGridPoint Q e o m j' c d) :
    ∃ x y h g, rc_count Q e o x ∧ rc_count Q e o y ∧ OPGridGap Q a c x ∧ OPGridGap Q b d y ∧
      am_mul Q e o x x h ∧ am_mul Q e o y y g ∧ IntrinsicSum Q h g u := by
  obtain ⟨a',b',c',d',x,y,h,g,first,last,hx,hy,gapx,gapy,xx,yy,hg⟩ := dist
  obtain ⟨aa,bb⟩ := op_grid_point_unique w hm ii first left
  obtain ⟨cc,dd⟩ := op_grid_point_unique w hm jj last right
  exact ⟨x,y,h,g,hx,hy,op_grid_gap_move w gapx aa cc,op_grid_gap_move w gapy bb dd,xx,yy,hg⟩

#print axioms OPGridDist
#print axioms op_grid_dist_exists
#print axioms op_grid_dist_move
#print axioms op_grid_dist_digits
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
