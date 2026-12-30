import BPoMaskTerm

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l n r s t u v x y A B C K U V W Y Z : X}

/-- In the two mask terms the same product jZ = KU occurs.
    Combine the multiple Z+C and the doubled square gap 2(V−U)
    to obtain the doubled mask sum. -/
theorem bpo_mask_balance (w : rw_marked Q e o f M D P)
    (prime : CountPrime Q e o n) (hr : rc_count Q e o r)
    (hj : rc_count Q e o j) (hK : Whole Q e o K)
    (rs : Aligned Q e s) (rd : Aligned Q e d)
    (ZC : IntrinsicSum Q Z C s) (ms : BPoMultiple Q e o n r s)
    (Ud : IntrinsicSum Q U d V) (nd : am_mul Q e o n d v) (mv : BPoMultiple Q e o n r v)
    (jZ : am_mul Q e o j Z i) (KU : am_mul Q e o K U i)
    (jC : am_mul Q e o j C g) (KV : am_mul Q e o K V Y)
    (gY : IntrinsicSum Q g Y W) (nW : am_mul Q e o n W l) : BPoMultiple Q e o n r l := by
  have rn := cd_axis w prime.1
  obtain ⟨L,js,_⟩ := am_total w (cd_axis w hj) s
  obtain ⟨S,Kd,_⟩ := am_total w (ad_axis w KV) d
  obtain ⟨_,nL,_⟩ := am_total w rn L
  obtain ⟨_,nS,_⟩ := am_total w rn S
  have LS := bp_sum w (ag_distrib w (an_swap w ZC) jC jZ js) gY
    (ag_distrib w Ud KU Kd KV)
  have mL := bpo_multiple_mul w prime ms (bpo_whole w prime (.inl hj)) (aq_comm w js rs)
  have left := bpo_multiple_mul w prime mL (bpo_whole w prime (.inl prime.1))
    (aq_comm w nL (am_closed w js rs))
  have right := bpo_multiple_mul w prime mv (bpo_whole w prime hK)
    (am_compose w nd (aq_comm w Kd rd) nS)
  exact bpo_multiple_add w prime hr left right (ag_distrib w LS nL nS nW)

/-- If both tangent readings are multiples of r after clearing away
    from two, the doubled mask sum and hence the mask itself are
    multiples. -/
theorem bpo_mask (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (pt : BUPoint Q e o A B x y) (cx : BPoClear Q e o n x) (cy : BPoClear Q e o n y)
    (xx : am_mul Q e o x x a) (aa : IntrinsicSum Q a a b)
    (ba : IntrinsicSum Q b a c) (cA : IntrinsicSum Q c A t)
    (mt : BPoMultiple Q e o n r t) (yy : IntrinsicSum Q y y u)
    (mu : BPoMultiple Q e o n r u) (hr : rc_count Q e o r) :
    BPoMultiple Q e o n r h := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨j,_,nn⟩ := cd_mul w prime.1 prime.1
  obtain ⟨N,q,J,K,C,V,g,Y,W,L,F,two',eN,NN,cubeQ,cubeA,BB,JC,KV,gY,WW,qL,NF⟩ := mask
  have Nn := grp.single two' two
  have en := (ag_rows w am_refl Nn am_refl).mp eN
  have jC := am_move w JC (am_congr w NN nn Nn Nn) am_refl am_refl
  have nF := am_move w NF Nn am_refl am_refl
  have hj := count_mul w prime.1 prime.1 nn
  have hq := count_add w (count_one w) prime.1 en
  have hK := bp_whole_cube w (.inl hq) cubeQ
  have hC := bp_whole_cube w hA cubeA
  have hV := whole_mul w hB hB BB
  have hW := whole_add w (whole_mul w (.inl hj) hC jC) (whole_mul w hK hV KV) gY
  have rn := cd_axis w prime.1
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
  have md := bpo_mask_shift w prime hr cx cy cA mt ((ri_double w two).mpr yy) mu
    en qa (aq_comm w xa ra) nr Ax RS TB yH pd nd rx
  obtain ⟨R₂,rr,_⟩ := am_total w (am_closed w xa ra) R
  obtain ⟨U,jR,_⟩ := am_total w (cd_axis w hj) R₂
  have pp := aq_quad w nn rr nr nr jR
  have ca := bpo_mul w prime cx cx xx
  have cp := bpo_mul w prime (bpo_whole w prime (.inl prime.1)) (bpo_mul w prime cx ca xa) nr
  obtain ⟨D₁,_,UD,nd₁,mD⟩ := bpo_mask_square w prime cp (bpo_whole w prime hB) pd nd md pp BB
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
  have mW := bpo_mask_balance w prime hr hj hK rs rd ZC ms UD nd₁ mD jZ KU jC KV gY nW
  obtain ⟨_,nL,_⟩ := am_total w rn L
  have mL := bpo_multiple_mul w prime mW (bpo_whole w prime hW) (am_compose w nW WW nL)
  have Lq := aq_comm w qL (am_closed w WW (ad_axis w WW))
  exact bpo_multiple_mul w prime mL (bpo_whole w prime (.inl hq)) (am_compose w nL Lq nF)

#print axioms bpo_mask_balance
#print axioms bpo_mask
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
