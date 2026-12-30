import BZReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c d n q A B J W Y : X}

/-- At W = −d the companion sum is s = 2d. Since J + Ws = d²,
    the discriminant is four copies of Ws. Multiplication by W
    gives four copies of the original ordinate test Y² = 2c. -/
theorem br_dual (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (hd : ZRational Q e o d) (cube : hs_cube Q e o d c)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (Wd : IntrinsicSum Q W d o) (yy : IntrinsicSum Q Y Y B) :
    BJPoint Q e o c d Y ↔ BZDual Q e o A J W B := by
  have grp := an_group w
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have hn := zr_whole w (.inl (rc_succ (count_one w) two))
  have hW := zr_neg w hd (an_swap w Wd)
  have rn := zr_axis w hn
  have rd := zr_axis w hd
  obtain ⟨j,dd,dj⟩ := id cube
  obtain ⟨s,nd,_⟩ := am_total w rn d
  have ds := ad_right w grp en am_one_left nd qd
  have WA := az_rotate w Wd ds (zero s).1
  obtain ⟨a,da,_⟩ := am_total w rd s
  obtain ⟨t,Ws,_⟩ := am_total w (zr_axis w hW) s
  have ja := ad_right w grp ds dd (aq_comm w da (am_closed w nd rd)) Ad
  have ta := ad_right w grp Wd Ws da am_zero_left
  have Jt := an_swap w (az_rotate w ta (an_swap w ja) (zero j).1)
  obtain ⟨F,nn,_⟩ := am_total w rn n
  have rF := am_closed w nn rn
  obtain ⟨z,Fj,_⟩ := am_total w rF j
  obtain ⟨h,Ft,_⟩ := am_total w rF t
  obtain ⟨u,nJ,_⟩ := am_total w rn J
  obtain ⟨l,nu,_⟩ := am_total w rn u
  have ss := aq_quad w nn dd nd nd Fj
  have JJ := (ri_double w two).mp nJ
  have uu := (ri_double w two).mp nu
  have lh := ag_distrib w Jt (am_compose w nn nJ nu) Ft Fj
  obtain ⟨C,nc,_⟩ := am_total w rn c
  obtain ⟨g,FC,_⟩ := am_total w rF C
  have sj := am_compose w nd dj nc
  have Wt := bhc_assoc w (bs_neg_sq w dd (an_swap w Wd)) Ws
    (aq_comm w sj (am_closed w dd rd))
  have Wh := raq_cross w Ft Wt FC
  have point := bsd_pullback (v:=Y) w cube ((ri_double w two).mp nc)
  have nY := (ri_double w two).mpr yy
  constructor
  · rintro ⟨_,hY,pt⟩
    exact ⟨hW,zr_add w hY hY yy,s,h,g,WA,⟨z,u,l,ss,JJ,uu,lh⟩,Wh,
      aq_quad w nn (point.mp pt) nY nY FC⟩
  rintro ⟨_,hB,S,H,G,WS,⟨Z,U,L,SS,JJ',UU,LH⟩,WH,BB⟩
  have sS := grp.single WA WS
  have uU := grp.single JJ JJ'
  have lL := grp.single ((ag_rows w uU uU am_refl).mp uu) UU
  have hH := grp.cancel ((ag_rows w lL am_refl am_refl).mp lh) LH (am_congr w ss SS sS sS)
  have gG := am_congr w Wh WH am_refl hH
  have live := ri_two_live w two
  have hY := bp_div w hn hB live nY
  obtain ⟨v,YY,_⟩ := am_total w (zr_axis w hY) Y
  have Cv := (am_cancel w (aq_live w nn live live) FC (aq_quad w nY nY nn YY BB)).mpr gG
  exact ⟨hd,hY,point.mpr (am_move w YY am_refl am_refl (am_rev Cv))⟩

#print axioms br_dual
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
