import BMvReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Deleting entries can only lower the positive double total.
    This also applies after reversing the sign of both rows. -/
theorem bng_keep (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (data : BOData Q e o G)
    (keep : ∀ i z, F i z → SameRow Q z o ∨ G i z)
    (hn : rc_count Q e o n) (hm : rc_count Q e o m) (nm : Within Q e o n m)
    (left : BOTotal Q e o (fun i z => BNpPart Q e o F i i z) n u)
    (right : BOTotal Q e o (fun i z => BNpPart Q e o G i i z) m v) :
    Within Q e o u v := by
  have first := bmag_part_data w src
  have next := bmag_part_data w data
  obtain ⟨r,old⟩ := bo_exists w (bo_sum_data w next) (rc_null am_refl) hn
  refine within_trans w ?_ (bsz_flat_mono w (bo_sum_data w next)
    (fun _ _ _ _ scan => (biv_seen w scan (fun _ _ _ _ _ => bnp_count w)).1) hn hm nm old right).2
  refine bsz_scan_le w (bo_sum_data w first) (bo_sum_data w next)
    (fun _ _ _ _ _ => bsz_scan_le w first next ?_) left old
  intro i a b hi ni ia ib
  obtain ⟨z,iz⟩ := src.1 i hi ni
  have part := bmag_part w src hi ni iz ia
  have drop : SameRow Q a o → Within Q e o a b := fun ao =>
    ⟨b,bnp_count w ib,an_swap w ((rc_add_zero w ao).mpr am_refl)⟩
  rcases src.2.1 i z hi ni iz with hz|⟨t,ht,tz⟩
  · have za := part.1 hz
    rcases keep i z iz with zo|read
    · exact drop (am_trans (am_rev za) zo)
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans (am_rev za) ((bmag_part w data hi ni read ib).1 hz))⟩
  exact drop (part.2 t ht tz)

/-- A single negative coefficient at d exchanges the two signs on
    multiplying any surviving index by d. At a deleted index both
    parts of the restricted row are zero. -/
theorem bng_opposite (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (unit : G e e) (fac : BBFactors Q e o G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dx : G d x) (negative : Smaller Q e o x o)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (di : am_mul Q e o d i j)
    (ia : BNpPart Q e o (BSpRough Q e o d G) i i a)
    (ib : BNpPart Q e o (BNpFlip Q o (BSpRough Q e o d G)) i i b)
    (ju : BNpPart Q e o G j j u) (jv : BNpPart Q e o (BNpFlip Q o G) j j v) :
    Within Q e o a v ∧ Within Q e o b u := by
  have rough := bsp_rough_data w data hd nd
  have neg := bnp_flip w rough
  have hj := count_mul w hd hi di
  have nj := aq_live w di nd ni
  obtain ⟨y,iy⟩ := rough.1 i hi ni
  have left := bmag_part w rough hi ni iy ia
  rcases iy with ⟨miss,yo⟩|⟨clean,read⟩
  · have ao := am_trans (am_rev (left.1 (rc_null yo))) yo
    have ho : rc_count Q e o o := rc_null am_refl
    have blank : BSpRough Q e o d G i o := .inl ⟨miss,am_refl⟩
    have bo := am_rev ((bmag_part w neg hi ni
      ⟨o,blank,(rc_add_zero w am_refl).mpr am_refl⟩ ib).1 ho)
    exact ⟨⟨v,bnp_count w jv,an_swap w ((rc_add_zero w ao).mpr am_refl)⟩,
      u,bnp_count w ju,an_swap w ((rc_add_zero w bo).mpr am_refl)⟩
  obtain ⟨z,jz⟩ := data.1 j hj nj
  have right := bmag_part w data hj nj jz ju
  have mult := bsl_product w data unit fac hd nd hi ni clean di dx read jz
  obtain ⟨r,hr,nr,xr⟩ := negative
  have flip := bcl_dilate w (data.2.1 i y hi ni read) am_one_left mult
    (.inr ⟨r,hr,xr,count_one w,be_pos w hr nr⟩)
  have kept : BSpRough Q e o d G i y := .inr ⟨clean,read⟩
  rcases flip with ⟨s,hs,ys,hz,sz⟩|⟨s,hs,zs,hy,ys⟩
  · have ao := left.2 s hs (an_swap w ys)
    have sb := (bmag_part w neg hi ni ⟨y,kept,ys⟩ ib).1 hs
    obtain ⟨k,hk,sk⟩ := sz
    exact ⟨⟨v,bnp_count w jv,an_swap w ((rc_add_zero w ao).mpr am_refl)⟩,
      k,hk,(ag_rows w sb am_refl (right.1 hz)).mp sk⟩
  have sv := (bmag_part w (bnp_flip w data) hj nj ⟨z,jz,zs⟩ jv).1 hs
  obtain ⟨t,yt⟩ := (an_group w).reversible.onto y o
  have bo := (bmag_part w neg hi ni ⟨y,kept,yt⟩ ib).2 y hy yt
  obtain ⟨k,hk,yk⟩ := ys
  exact ⟨⟨k,hk,(ag_rows w (left.1 hy) am_refl sv).mp yk⟩,
    u,bnp_count w ju,an_swap w ((rc_add_zero w bo).mpr am_refl)⟩

/-- At d n the cancellation of the original double total covers
    the absolute double total through n on indices coprime to d.
    Only the sign at d is required, with no condition on its powers. -/
theorem bng_rough (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dx : G d x) (negative : Smaller Q e o x o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (dn : am_mul Q e o d n m)
    (cost : BOTotal Q e o (BSmSize Q e o (BSpRough Q e o d G)) n a)
    (loss : BClLoss Q e o G m b y c) :
    Within Q e o a c := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have fac := bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path
  have unit := bk_unit w (bu_start am_refl am_refl) path
  have rough := bsp_rough_data w data hd nd
  have hm := count_mul w hd hn dn
  have nm := aq_live w dn nd nn
  have le := divisor_within w hn nm ⟨d,hd,aq_comm w dn (cd_axis w hn)⟩
  have up := bmag_part_data w data
  have down := bmag_part_data w (bnp_flip w data)
  have pos := bmag_part_data w rough
  have neg := bmag_part_data w (bnp_flip w rough)
  obtain ⟨u,left⟩ := (bo_sum_data w (bo_sum_data w pos)).1 n hn nn
  obtain ⟨v,right⟩ := (bo_sum_data w (bo_sum_data w neg)).1 n hn nn
  obtain ⟨s,first⟩ := (bo_sum_data w (bo_sum_data w up)).1 m hm nm
  obtain ⟨t,last⟩ := (bo_sum_data w (bo_sum_data w down)).1 m hm nm
  have uv := (bcl_parts w rough left right cost).1
  obtain ⟨_,_,r,_,sign,same⟩ := bcl_forced w hA hB mask path m hm nm
  have rc := (same h i G b y c mask am_refl path loss).2.2
  rcases sign s t first last with ⟨_,ss⟩|⟨_,tt⟩
  · have us : Within Q e o u s := by
      refine bng_keep w rough data ?_ hn hm le left first
      rintro _ _ (⟨_,xo⟩|⟨_,ix⟩)
      · exact .inl xo
      exact .inr ix
    have vs : Within Q e o v s := by
      refine bcl_double w neg up (fun _ _ _ _ => bnp_count w) hd nd ?_ dn right first
      intro j k l q hj nj dj jl kq
      obtain ⟨_,jp⟩ := pos.1 j hj nj
      obtain ⟨_,kv⟩ := down.1 k (count_mul w hd hj dj) (aq_live w dj nd nj)
      exact (bng_opposite w data unit fac hd nd dx negative hj nj dj jp jl kq kv).2
    exact bds_harmonic_add w us vs uv ((ag_rows w am_refl am_refl rc).mp ss)
  have ut : Within Q e o u t := by
    refine bcl_double w pos down (fun _ _ _ _ => bnp_count w) hd nd ?_ dn left last
    intro j k l q hj nj dj jl kq
    obtain ⟨_,jv⟩ := neg.1 j hj nj
    obtain ⟨_,kp⟩ := up.1 k (count_mul w hd hj dj) (aq_live w dj nd nj)
    exact (bng_opposite w data unit fac hd nd dx negative hj nj dj jl jv kp kq).1
  have vt : Within Q e o v t := by
    refine bng_keep w (bnp_flip w rough) (bnp_flip w data) ?_ hn hm le right last
    rintro j l ⟨q,⟨_,qo⟩|⟨_,jq⟩,ql⟩
    · exact .inl ((rc_add_zero w qo).mp (an_swap w ql))
    exact .inr ⟨q,jq,ql⟩
  exact bds_harmonic_add w ut vt uv ((ag_rows w am_refl am_refl rc).mp tt)

#print axioms bng_keep
#print axioms bng_opposite
#print axioms bng_rough
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
