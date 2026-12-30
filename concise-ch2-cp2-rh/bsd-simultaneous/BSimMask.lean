import BSimMaskTerm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n r s t u v x y A B C K U V W Y Z : X}

/-- The scale n = 1 + 1 comes directly from the mask. The prime
    m at which we clear both tangent readings is arbitrary. -/
theorem bsim_mask (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o m)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (pt : BUPoint Q e o A B x y) (cx : BPoClear Q e o m x) (cy : BPoClear Q e o m y)
    (xx : am_mul Q e o x x a) (aa : IntrinsicSum Q a a b)
    (ba : IntrinsicSum Q b a c) (cA : IntrinsicSum Q c A t)
    (mt : BPoMultiple Q e o m r t) (yy : IntrinsicSum Q y y u)
    (mu : BPoMultiple Q e o m r u) (hr : rc_count Q e o r) :
    BPoMultiple Q e o m r h := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨n,q,j,K,C,V,g,Y,W,L,F,two,en,nn,cubeQ,cubeA,BB,jC,KV,gY,WW,qL,nF⟩ := mask
  have hn := rc_succ (count_one w) two
  have hj := count_mul w hn hn nn
  have hq := count_add w (count_one w) hn en
  have hK := bp_whole_cube w (.inl hq) cubeQ
  have hC := bp_whole_cube w hA cubeA
  have hV := whole_mul w hB hB BB
  have hW := whole_add w (whole_mul w (.inl hj) hC jC) (whole_mul w hK hV KV) gY
  have rn := cd_axis w hn
  have rq := cd_axis w hq
  have rx := ad_axis w xx
  have ra := am_closed w xx rx
  obtain ⟨R,S,T,H,_,cube,Ax,RS,TB,y2,yo⟩ := pt.2.2
  obtain ⟨_,xx',xa'⟩ := id cube
  have xa := am_move w xa' am_refl (am_congr w xx' xx am_refl am_refl) am_refl
  have yH := am_move w y2 am_refl am_refl ((rc_add_zero w am_refl).mp yo)
  obtain ⟨_,prod,_⟩ := am_total w rq a
  have qa := am_move w prod am_refl am_refl (grp.single
    (ad_right w grp (an_swap w en) ((ri_double w two).mpr aa) am_one_left prod) ba)
  obtain ⟨p,nr,_⟩ := am_total w rn R
  obtain ⟨d,pd⟩ := grp.reversible.onto p B
  obtain ⟨_,nd,_⟩ := am_total w rn d
  have md := bsim_mask_shift w prime hn hr cx cy cA mt ((ri_double w two).mpr yy) mu
    en qa (aq_comm w xa ra) nr Ax RS TB yH pd nd rx
  obtain ⟨R₂,rr,_⟩ := am_total w (am_closed w xa ra) R
  obtain ⟨U,jR,_⟩ := am_total w (cd_axis w hj) R₂
  have pp := aq_quad w nn rr nr nr jR
  have ca := bpo_mul w prime cx cx xx
  have cp := bpo_mul w prime (bpo_whole w prime (.inl hn)) (bpo_mul w prime cx ca xa) nr
  obtain ⟨l,pB⟩ := plus p B
  obtain ⟨D₁,dl,_⟩ := am_total w (az_diff_axis w (ad_axis w pp) (ad_axis w BB) pd) l
  have UD := bp_square_gap w pp BB pB pd dl
  obtain ⟨_,nd₁,_⟩ := am_total w rn D₁
  have mD := bpo_multiple_mul w prime md (bpo_add w prime cp (bpo_whole w prime hB) pB)
    (am_compose w nd dl nd₁)
  obtain ⟨Z,KR,_⟩ := am_total w (ad_axis w KV) R₂
  have cubeC := hs_cube_product w cubeQ (hs_cube_product w cube cube xx rr) qa KR
  obtain ⟨s,ZC⟩ := plus Z C
  have cc := bpo_mul w prime (bpo_whole w prime (.inl hq)) ca qa
  have ms := bpo_mask_cube w prime hr cc (bpo_whole w prime hA) cA mt cubeC cubeA ZC
  obtain ⟨_,KU,_⟩ := am_total w (ad_axis w KV) U
  have jZ := packet_commute w KR jR KU
  have r₂ := am_closed w rr (ad_axis w rr)
  have rs := an_sum_axis w (am_closed w KR r₂) (am_star_axis w (whole_real w hC)) ZC
  have rd := az_diff_axis w (am_closed w jR r₂) (am_star_axis w (whole_real w hV)) UD
  obtain ⟨_,nW,_⟩ := am_total w rn W
  have mW := bsim_mask_balance w prime hn hr hj hK rs rd ZC ms UD nd₁ mD jZ KU jC KV gY nW
  obtain ⟨_,nL,_⟩ := am_total w rn L
  have mL := bpo_multiple_mul w prime mW (bpo_whole w prime hW) (am_compose w nW WW nL)
  have Lq := aq_comm w qL (am_closed w WW (ad_axis w WW))
  exact bpo_multiple_mul w prime mL (bpo_whole w prime (.inl hq)) (am_compose w nL Lq nF)

#print axioms bsim_mask
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
