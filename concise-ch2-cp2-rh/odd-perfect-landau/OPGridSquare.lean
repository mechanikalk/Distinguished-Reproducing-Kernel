import OPGridLevelJoin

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
variable {aa cc ac : X}

/-- When c = a + d the two squares exceed the two mixed products
    by exactly the square of d. -/
theorem op_grid_square_gap (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hc : rc_count Q e o c) (hd : rc_count Q e o d)
    (ad : IntrinsicSum Q a d c) (dd : am_mul Q e o d d r)
    (ha2 : am_mul Q e o a a aa) (hc2 : am_mul Q e o c c cc) (hac : am_mul Q e o a c ac)
    (twice : IntrinsicSum Q ac ac t) (squares : IntrinsicSum Q aa cc u) :
    IntrinsicSum Q t r u := by
  obtain ⟨x,_,ax⟩ := cd_mul w ha hd
  obtain ⟨y,_,cy⟩ := cd_mul w hc hd
  have left := ag_distrib w ad ha2 ax hac
  have right := ag_distrib w ad (aq_comm w hac (cd_axis w hc)) cy hc2
  have gap := ad_right w (an_group w) ad ax dd cy
  obtain ⟨s,middle⟩ := (an_group w).reversible.toProbeSum.total ac x
  exact bezout_translate w (bezout_translate w gap middle right)
    (az_rotate w left (an_swap w middle) twice) squares

/-- The counting distance gives the same square in either order. -/
theorem op_grid_square_exact (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hc : rc_count Q e o c)
    (ha2 : am_mul Q e o a a aa) (hc2 : am_mul Q e o c c cc) (hac : am_mul Q e o a c ac)
    (twice : IntrinsicSum Q ac ac t) (squares : IntrinsicSum Q aa cc u) :
    ∃ d r, rc_count Q e o d ∧ (IntrinsicSum Q a d c ∨ IntrinsicSum Q c d a) ∧
      am_mul Q e o d d r ∧ IntrinsicSum Q t r u := by
  obtain ⟨d,hd,order⟩ := rc_distance w ha hc
  obtain ⟨r,_,dd⟩ := cd_mul w hd hd
  refine ⟨d,r,hd,order,dd,?_⟩
  rcases order with ad|cd
  · exact op_grid_square_gap w ha hc hd ad dd ha2 hc2 hac twice squares
  exact op_grid_square_gap w hc ha hd cd dd hc2 ha2 (aq_comm w hac (cd_axis w hc))
    twice (an_swap w squares)

theorem op_grid_square (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hc : rc_count Q e o c)
    (ha2 : am_mul Q e o a a aa) (hc2 : am_mul Q e o c c cc) (hac : am_mul Q e o a c ac)
    (twice : IntrinsicSum Q ac ac t) (squares : IntrinsicSum Q aa cc u) :
    Within Q e o t u := by
  obtain ⟨d,r,hd,_,dd,tr⟩ := op_grid_square_exact w ha hc ha2 hc2 hac twice squares
  exact ⟨r,count_mul w hd hd dd,tr⟩

/-- A bound in the opposite direction forces the two input rows to agree. -/
theorem op_grid_square_reverse (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hc : rc_count Q e o c)
    (ha2 : am_mul Q e o a a aa) (hc2 : am_mul Q e o c c cc) (hac : am_mul Q e o a c ac)
    (twice : IntrinsicSum Q ac ac t) (squares : IntrinsicSum Q aa cc u)
    (ut : Within Q e o u t) : SameRow Q a c := by
  obtain ⟨d,r,hd,order,dd,tr⟩ := op_grid_square_exact w ha hc ha2 hc2 hac twice squares
  have eq := count_bound_antisymm w ut ⟨r,count_mul w hd hd dd,tr⟩
  have law := an_group w
  have ro := law.cancel tr (law.reversible.toProbeSum.zero (ra_origin w) t).2 eq
  have dz : SameRow Q d o := ((am_zero w dd).mp ro).elim id id
  rcases order with ad|cd
  · exact (rc_add_zero w dz).mp ad
  exact am_rev ((rc_add_zero w dz).mp cd)

#print axioms op_grid_square_gap
#print axioms op_grid_square_exact
#print axioms op_grid_square
#print axioms op_grid_square_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
