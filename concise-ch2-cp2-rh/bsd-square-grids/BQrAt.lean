import BFsReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k : X} {G : X → X → Prop}

/-- At either endpoint i ≤ q use the actual triangle there. The same
    allowance c q covers the finite prefix at both endpoints. -/
theorem bqr_at_point (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (thin : BOThin Q e o G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ c, rc_count Q e o c ∧ ∀ i j q a b x y z, rc_count Q e o i → rc_count Q e o q →
      Within Q e o i q → SameRow Q i j → BOTotal Q e o G i a →
      BOTotal Q e o (BAOnes Q e) j b → am_mul Q e o k a x → am_mul Q e o c q y →
      IntrinsicSum Q b y z → Box Q e o x z := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  have hd := rc_succ (count_one w) two
  have nd := ri_two_live w two
  obtain ⟨m,hm,dk⟩ := cd_mul w hd hk
  obtain ⟨l,hl,late⟩ := thin m hm (aq_live w dk nd nk)
  have sums := bo_sum_data w (bo_sum_data w data)
  obtain ⟨r,hr,early⟩ := bds_finite w sums hl
  obtain ⟨c,hc,kr⟩ := cd_mul w hk hr
  refine ⟨c,hc,?_⟩
  intro i j q a b x y z hi hq iq ij hit tri ka cq by'
  have hb := (biv_seen w tri (fun _ _ ht _ _ read =>
    count_move w ht (am_rev (ba_triangle_scan w read)))).1
  have hy := count_mul w hc hq cq
  rcases hs_row_cases w i o with io|ni
  · exact ⟨o,rc_null am_refl,⟨z,count_add w hb hy by',
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) z).1⟩,
      .inl ((am_zero w ka).mpr (.inr (bk_empty w io hit)))⟩
  obtain ⟨s,hs,is'|ls⟩ := rc_distance w hi hl
  · have cy := be_mono w hc (within_trans w (be_pos w hi ni) iq)
      (am_one_right w (cd_axis w hc)) cq
    exact be_extent w (within_trans w cy ⟨b,hb,an_swap w by'⟩)
      (bq_box_mul w (be_self w hk) (early i a hi ni ⟨s,hs,is'⟩ hit) ka kr)
  obtain ⟨v,_,ii⟩ := cd_mul w hi hi
  obtain ⟨u,ma,_⟩ := am_total w (cd_axis w hm) a
  obtain ⟨t,bb⟩ := plus b b
  have vt := ba_lower w (count_move w hi ij) (am_move w ii ij ij am_refl) tri bb
  have hx := whole_mul w (.inl hk) (sums.2.1 i a hi ni hit) ka
  exact be_extent w ⟨y,hy,by'⟩ (be_drop w hd nd hb hx (bhc_assoc w dk ka ma)
    ((ri_double w two).mpr bb) (be_extent w vt (late i a u v hi ni ⟨s,hs,ls⟩ hit ma ii)))

/-- The two scans have the same quotient, remainder and interpolation
    weights. Their combined allowance d c q is at most c n. -/
theorem bqr_at (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (thin : BOThin Q e o G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ c, rc_count Q e o c ∧ ∀ n d v u x y z, rc_count Q e o n → rc_count Q e o d →
      ¬ SameRow Q d o → BKAt Q e o G n d v → BKAt Q e o (BAOnes Q e) n d u →
      am_mul Q e o k v x → am_mul Q e o c n y → IntrinsicSum Q u y z → Box Q e o x z := by
  obtain ⟨c,hc,point⟩ := bqr_at_point w data thin hk nk
  refine ⟨c,hc,?_⟩
  intro n d v u x y z hn hd nd hit tri kv cn uy
  obtain ⟨i,q,r,s,t,A,B,a,b,_,hi,iq,div,re,hs,st,old,now,_,_,_,sA,tB,ab⟩ :=
    bk_interpolate w data hd nd hn hit
  obtain ⟨j,Q',_,_,_,E,F,g,h,_,hj,jQ,alt,re',_,st',first,last,_,_,_,sg,th,gh⟩ :=
    bk_interpolate w (ba_ones w) hd nd hn tri
  obtain ⟨qq,rr⟩ := residue_unique w hd div alt
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have tt := grp.single ((ag_rows w rr am_refl am_refl).mp re) re'
  have ss := grp.cancel (an_swap w ((ag_rows w am_refl tt am_refl).mp st)) (an_swap w st') am_refl
  have ij : SameRow Q i j := by
    rcases iq with ⟨io,qo⟩|ie
    · have jo := (jQ.resolve_right (fun je => roc_live w hj je (am_trans (am_rev qq) qo))).1
      exact am_trans io (am_rev jo)
    exact rc_injective w ie (jQ.resolve_left (fun h => roc_live w hi ie (am_trans qq h.2))) qq
  have le : Within Q e o i q := by
    rcases iq with ⟨io,qo⟩|ie
    · exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_trans io (am_rev qo))⟩
    exact ⟨e,count_one w,ie⟩
  obtain ⟨hq,hr,_,l,dq,lr⟩ := div
  have ht := rc_succ hr re
  obtain ⟨p,hp,cq⟩ := cd_mul w hc hq
  obtain ⟨L,Ep⟩ := plus E p
  obtain ⟨R,Fp⟩ := plus F p
  obtain ⟨U,kA,_⟩ := am_total w (cd_axis w hk) A
  obtain ⟨V,kB,_⟩ := am_total w (cd_axis w hk) B
  have left := point i j q A E U p L hi hq le ij old first kA cq Ep
  have right := point q Q' q B F V p R hq hq (bo_inside w) qq now last kB cq Fp
  obtain ⟨P',_,sp⟩ := cd_mul w hs hp
  obtain ⟨T,_,tp⟩ := cd_mul w ht hp
  obtain ⟨D',_,dp⟩ := cd_mul w hd hp
  obtain ⟨Y,ud⟩ := plus u D'
  obtain ⟨I,sL,_⟩ := am_total w (cd_axis w hs) L
  obtain ⟨J,tR,_⟩ := am_total w (cd_axis w ht) R
  have IJ := bp_grid w gh (ad_right w grp st sp tp dp) ud
    (ag_distrib w Ep (am_move w sg (am_rev ss) am_refl am_refl) sp sL)
    (ag_distrib w Fp (am_move w th (am_rev tt) am_refl am_refl) tp tR)
  obtain ⟨_,ka,_⟩ := am_total w (cd_axis w hk) a
  obtain ⟨_,kb,_⟩ := am_total w (cd_axis w hk) b
  have dy := be_mono w hc ⟨r,hr,lr⟩ (packet_commute w dq cq dp) cn
  exact be_extent w (bds_harmonic_add w (bo_inside w) dy ud uy)
    (be_plus w (bq_box_mul w (be_self w hs) left (packet_commute w kA sA ka) sL)
      (bq_box_mul w (be_self w ht) right (packet_commute w kB tB kb) tR)
      (ag_distrib w ab ka kb kv) IJ)

#print axioms bqr_at_point
#print axioms bqr_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
