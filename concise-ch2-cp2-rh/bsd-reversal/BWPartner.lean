import BNReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d n q m A H E J F V B Z T S s h : X}

/-- Since A² = 3J and VZ = −J, the excess of (V + A)² over 4J
    is V times the shifted sum V + Z + 2A. -/
theorem bw_delta (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (jf : IntrinsicSum Q J F o)
    (vZ : am_mul Q e o V Z F) (sum : IntrinsicSum Q V Z S)
    (va : IntrinsicSum Q V A s) (sh : IntrinsicSum Q S H T)
    (vt : am_mul Q e o V T h) : BZDelta Q e o J s h := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have av := ad_axis w vZ
  obtain ⟨u,jj⟩ := plus J J
  obtain ⟨l,uu⟩ := plus u u
  obtain ⟨p,qJ,_⟩ := am_total w (ad_axis w qd) J
  have AA := packet_commute w qd Ad qJ
  have Ju := ad_right w grp en am_one_left ((ri_double w two).mpr jj) qJ
  have lF := ro_back w (an_swap w (az_rotate w jj Ju uu)) jf
  obtain ⟨R,vH⟩ := plus V H
  obtain ⟨z,ss,_⟩ := am_total w (an_sum_axis w av (ad_axis w Ad) va) s
  obtain ⟨_,vR,_⟩ := am_total w av R
  have diff := bp_square_gap w AA ss (an_swap w (defect_assoc w va aa vH))
    (an_swap w va) vR
  have fp := ag_distrib w (an_swap w (bp_swap w sum sh vH)) vZ vR vt
  exact ⟨z,u,l,ss,jj,uu,az_rotate w lF fp diff⟩

/-- For a live V and its partner VZ = −J, the companion point test
    is equivalent to the signed sum rule V + Z = m² − 2A. -/
theorem bw_partner (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o)
    (jf : IntrinsicSum Q J F o) (vZ : am_mul Q e o V Z F)
    (nv : ¬ SameRow Q V o) (mv : am_mul Q e o m V B)
    (mm : am_mul Q e o m m T) (sum : IntrinsicSum Q V Z S)
    (hv : ZRational Q e o V) (hb : ZRational Q e o B) :
    BZDual Q e o A J V B ↔ IntrinsicSum Q T E S := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have av := ad_axis w vZ
  obtain ⟨s,va⟩ := plus V A
  obtain ⟨x,sh⟩ := plus S H
  obtain ⟨h,vx,_⟩ := am_total w av x
  obtain ⟨g,vh,_⟩ := am_total w av h
  have delta := bw_delta w two en qd Ad aa jf vZ sum va sh vx
  have xe := ro_back w sh he
  obtain ⟨_,vv,_⟩ := am_total w av V
  have vm := aq_comm w mv av
  have vvx := am_compose w vv vx vh
  constructor
  · rintro ⟨_,_,s',h',g',va',⟨_,_,_,ss',jj',uu',lh'⟩,vh',bb⟩
    obtain ⟨_,_,_,ss,jj,uu,lh⟩ := delta
    have sS := grp.single va va'
    have uU := grp.single jj jj'
    have lL := grp.single ((ag_rows w uU uU am_refl).mp uu) uu'
    have hH := grp.cancel ((ag_rows w lL am_refl am_refl).mp lh) lh'
      (am_congr w ss ss' sS sS)
    have gG := am_congr w vh vh' am_refl hH
    have xt := (am_cancel w (aq_live w vv nv nv) vvx (aq_quad w vm vm vv mm bb)).mpr gG
    exact (ag_rows w xt am_refl am_refl).mp xe
  intro te
  have xt := grp.cancel (an_swap w xe) (an_swap w te) am_refl
  have vvt := am_move w vvx am_refl xt am_refl
  exact ⟨hv,hb,s,h,g,va,delta,vh,aq_quad w vv mm vm vm vvt⟩

#print axioms bw_delta
#print axioms bw_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
