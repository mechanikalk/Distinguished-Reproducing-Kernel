import BSNecessaryExpand

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b d j l m n q s t u x B H S T : X}

/-- For twice u equal to l and lt equal to a, the two squares
    double to b + B and b − B respectively. Their sum is b. -/
theorem bs_half_parts (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (bB : IntrinsicSum Q b B H)
    (Bj : IntrinsicSum Q B j b) (Hj : am_mul Q e o H j s) (live : ¬ SameRow Q H o)
    (HH : IntrinsicSum Q H H S) (ll : am_mul Q e o l l S)
    (half : IntrinsicSum Q u u l) (lt : am_mul Q e o l t a)
    (uu : am_mul Q e o u u m) (tt : am_mul Q e o t t n) :
    IntrinsicSum Q m n b := by
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  obtain ⟨_,ul,_⟩ := am_total w (ad_axis w uu) l
  have eq := ri_half_unique w (ad_right w grp half ul ul ll) HH am_refl
  have mm := ag_distrib w half uu uu (am_move w ul am_refl am_refl eq)
  obtain ⟨h,nn⟩ := add n n
  obtain ⟨_,Hn,_⟩ := am_total w (ad_axis w Hj) n
  obtain ⟨_,Hh,_⟩ := am_total w (ad_axis w Hj) h
  have both := ad_right w grp HH Hn Hn (aq_quad w lt lt ll tt aa)
  have hj := (am_cancel w live Hh Hj).mpr (grp.single (ag_distrib w nn Hn Hn Hh) both)
  obtain ⟨_,bb⟩ := add b b
  obtain ⟨_,mn⟩ := add m n
  have sum := bp_grid w mm ((ag_rows w am_refl am_refl hj).mp nn)
    (defect_assoc w bB Bj bb) mn mn
  exact (ag_rows w am_refl am_refl (ri_half_unique w sum bb am_refl)).mp mn

/-- The square gap forces b + B to be live before any division.
    The witness uses the two rational coefficients l/2 and 1/l. -/
theorem bs_recover (w : rw_marked Q e o f M D P)
    (aa : am_mul Q e o a a s) (nq : ¬ SameRow Q q o)
    (qs : IntrinsicSum Q q s o) (rb : ZRational Q e o b) (bb : am_mul Q e o b b d)
    (qd : IntrinsicSum Q q d T) (ba : IntrinsicSum Q b a x)
    (test : BCSecond Q e o b T) :
    ∃ y, BSRow Q e o a y ∧ am_mul Q e o y y x := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have add := grp.reversible.toProbeSum.total
  obtain ⟨B,H,S,rB,BB,bB,HH,l,rl,ll⟩ := test
  obtain ⟨j,Bj⟩ := grp.reversible.onto B b
  obtain ⟨_,jH,_⟩ := am_total w (zr_axis w (zr_sub w rb rB Bj)) H
  have Ts := defect_assoc w (an_swap w qd) qs (zero d).2
  have eq := grp.cancel (bp_square_gap w BB bb (an_swap w bB) Bj jH) Ts am_refl
  have Hj := aq_comm w (am_move w jH am_refl am_refl eq) (zr_axis w (zr_add w rb rB bB))
  have live : ¬ SameRow Q H o := fun ho =>
    nq ((rc_add_zero w ((am_zero w Hj).mpr (.inl ho))).mp qs)
  have nl : ¬ SameRow Q l o := fun lo =>
    live (ri_half_unique w HH (zero o).1 ((am_zero w ll).mpr (.inl lo)))
  have one := zr_whole w (.inl (count_one w))
  obtain ⟨p,two⟩ := add e e
  have rp := zr_add w one one two
  obtain ⟨u,up⟩ := ap_divide w (zr_axis w rp) (zr_axis w rl) (ri_two_live w two)
  have pu := aq_comm w up (zr_axis w rp)
  have half := (ri_double w two).mp pu
  obtain ⟨v,rv,_,_,lv,_⟩ := am_inverse w (zr_axis w rl) nl
  obtain ⟨t,va,_⟩ := am_total w rv a
  obtain ⟨_,raw,_⟩ := am_total w (zr_axis w rl) t
  have lt := am_move w raw am_refl am_refl (am_rev (am_assoc w lv va am_one_left raw))
  obtain ⟨y,uy⟩ := add u t
  obtain ⟨_,uu,_⟩ := am_total w (ad_axis w up) u
  obtain ⟨_,tt,_⟩ := am_total w (am_closed w va (ad_axis w aa)) t
  obtain ⟨_,ut,_⟩ := am_total w (ad_axis w up) t
  have mn := bs_half_parts w aa bB Bj Hj live HH ll half lt uu tt
  have kk := ad_right w grp half ut ut lt
  exact ⟨y,⟨u,v,t,bp_div w rp rl (ri_two_live w two) pu,bp_div w rl one nl lv,va,uy⟩,
    (bs_expand w uu tt ut uy mn kk).mpr ba⟩

#print axioms bs_half_parts
#print axioms bs_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
