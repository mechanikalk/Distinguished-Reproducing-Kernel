import BSpReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f A B h x y a b c : X}

/-- At a point with 3x² + A = 0, a blank ordinate would force B = 2x³.
    The two terms of the mask would then cancel before the final square. -/
theorem bcu_smooth (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (pt : BUPoint Q e o A B x y)
    (xx : am_mul Q e o x x a) (xx2 : IntrinsicSum Q a a b)
    (xx3 : IntrinsicSum Q b a c) (zero : IntrinsicSum Q c A o) : ¬ SameRow Q y o := by
  intro yo
  have grp := an_group w
  have unique := ((bu_mask w hA hB).2 h mask).2.2
  obtain ⟨n,q,j,k,C,D,g,Y,_,_,_,two,en,nn,cubeQ,cubeA,BB,jC,kD,_,_,ql,_⟩ := mask
  obtain ⟨_,_,r,s,t,u,v,cube,Ax,rs,tB,yy,vo⟩ := pt
  obtain ⟨_,xx',xr⟩ := id cube
  have xa := am_move w xr am_refl (am_congr w xx' xx am_refl am_refl) am_refl
  have ra := am_closed w xx (ad_axis w xx)
  have ar := aq_comm w xa ra
  have rq := ad_axis w ql
  obtain ⟨_,prod,_⟩ := am_total w rq a
  have qa := am_move w prod am_refl am_refl (grp.single
    (ad_right w grp (an_swap w en) ((ri_double w two).mpr xx2) am_one_left prod) xx3)
  obtain ⟨P,nr,_⟩ := am_total w (ad_axis w nn) r
  obtain ⟨T,qr,_⟩ := am_total w rq r
  have rP := ad_right w grp en am_one_left nr qr
  have Ts := ad_right w grp zero (am_compose w qa ar qr) Ax am_zero_left
  have uo := am_trans (am_rev ((rc_add_zero w am_refl).mp vo))
    ((am_zero w yy).mpr (.inl yo))
  have nB := am_move w nr am_refl am_refl (grp.cancel (bp_swap w rP Ts rs) tB (am_rev uo))
  obtain ⟨R,rr,_⟩ := am_total w (am_closed w xa ra) r
  have jR := aq_quad w nB nB nn rr BB
  obtain ⟨Z,kR,_⟩ := am_total w (ad_axis w kD) R
  have jZ := packet_commute w kR jR kD
  obtain ⟨L,cc,cL⟩ := hs_cube_product w cubeQ (hs_cube_product w cube cube xx rr) qa kR
  obtain ⟨W,AA,AW⟩ := id cubeA
  obtain ⟨_,Ac,_⟩ := am_total w (ad_axis w AA) c
  have LW := grp.cancel (ad_right w grp (an_swap w zero) Ac cc am_zero_left)
    (ag_distrib w zero Ac AA (am_zero_right w (ad_axis w AA))) am_refl
  have ZC := ad_right w grp zero cL (am_move w AW am_refl (am_rev LW) am_refl) am_zero_left
  have gY := ag_distrib w (an_swap w ZC) jC jZ (am_zero_right w (ad_axis w jC))
  exact nh (unique o ⟨n,q,j,k,C,D,g,Y,o,o,o,two,en,nn,cubeQ,cubeA,BB,jC,kD,gY,
    am_zero_left,am_zero_right w rq,am_zero_right w (ad_axis w nn)⟩)

#print axioms bcu_smooth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
