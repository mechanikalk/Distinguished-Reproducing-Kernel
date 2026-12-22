import OPGridDistRows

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

/-- The two index rows determine one distance row. -/
theorem op_grid_dist_unique {i' j' : X} (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (ii : SameRow Q i i') (jj : SameRow Q j j')
    (first : OPGridDist Q e o m i j u) (second : OPGridDist Q e o m i' j' v) :
    SameRow Q u v := by
  obtain ⟨a,b,c,d,x,y,h,g,left,right,hx,hy,gapx,gapy,xx,yy,hg⟩ := second
  obtain ⟨x',y',h',g',hx',hy',gapx',gapy',xx',yy',hg'⟩ :=
    op_grid_dist_digits w hm ii jj first left right
  have sx := op_grid_gap_unique w hx' hx gapx' gapx
  have sy := op_grid_gap_unique w hy' hy gapy' gapy
  have sh := am_congr w xx' xx sx sx
  have sg := am_congr w yy' yy sy sy
  exact (an_group w).single ((ag_rows w sh sg am_refl).mp hg') hg

/-- A zero distance forces agreement of both endpoint rows. -/
theorem op_grid_dist_zero (w : rw_marked Q e o f M D P)
    (dist : OPGridDist Q e o m i j u) (uo : SameRow Q u o) : SameRow Q i j := by
  obtain ⟨a,b,c,d,x,y,h,g,left,right,hx,hy,gapx,gapy,xx,yy,hg⟩ := dist
  obtain ⟨ho,go⟩ := ro_proper w (roc_nonnegative w (count_mul w hx hx xx))
    (roc_nonnegative w (count_mul w hy hy yy)) ((ag_rows w am_refl am_refl uo).mp hg)
  have xo := ((am_zero w xx).mp ho).elim id id
  have yo := ((am_zero w yy).mp go).elim id id
  exact op_grid_point_same w left right (op_grid_gap_zero w gapx xo) (op_grid_gap_zero w gapy yo)

/-- Every witness at distinct ordered indices below the square
    is a positive count bounded by two copies of the square. -/
theorem op_grid_dist_bound (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (mm : am_mul Q e o m m l) (ll : IntrinsicSum Q l l z)
    (ij : Smaller Q e o i j) (jl : Smaller Q e o j l)
    (dist : OPGridDist Q e o m i j u) :
    rc_count Q e o u ∧ (¬ SameRow Q u o) ∧ Within Q e o u z := by
  have nu : ¬ SameRow Q u o := fun uo =>
    read_no_back w ij ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_rev (op_grid_dist_zero w dist uo))⟩
  obtain ⟨a,b,c,d,x,y,h,g,left,right,hx,hy,gapx,gapy,xx,yy,hg⟩ := dist
  obtain ⟨k,hk,_,ik⟩ := ij
  have il := op_limit_strict w (residue_count w hm left) (count_mul w hm hm mm) ⟨k,hk,ik⟩ jl
  obtain ⟨am,bm⟩ := op_grid_point_small w hm mm il left
  obtain ⟨cm,dm⟩ := op_grid_point_small w hm mm jl right
  obtain ⟨p,hp,_,xp⟩ := op_grid_gap_small w hm left.1 right.1 am cm hx gapx
  obtain ⟨q,hq,_,yq⟩ := op_grid_gap_small w hm left.2.1 right.2.1 bm dm hy gapy
  have hl := op_mul_limits w hm hx ⟨p,hp,xp⟩ ⟨p,hp,xp⟩ xx mm
  have gl := op_mul_limits w hm hy ⟨q,hq,yq⟩ ⟨q,hq,yq⟩ yy mm
  exact ⟨count_add w (count_mul w hx hx xx) (count_mul w hy hy yy) hg,nu,op_limit_add w hl gl hg ll⟩

#print axioms op_grid_dist_unique
#print axioms op_grid_dist_zero
#print axioms op_grid_dist_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
