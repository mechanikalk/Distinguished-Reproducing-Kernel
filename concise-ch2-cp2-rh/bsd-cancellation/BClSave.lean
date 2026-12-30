import BClMap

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

/-- The sum of the two signs gives the total of the magnitudes. -/
theorem bcl_parts (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F)
    (left : BOTotal Q e o (fun i z => BNpPart Q e o F i i z) n u)
    (right : BOTotal Q e o (fun i z => BNpPart Q e o (BNpFlip Q o F) i i z) n v)
    (cost : BOTotal Q e o (BSmSize Q e o F) n a) :
    IntrinsicSum Q u v a ∧ ∀ s, BOTotal Q e o F n s → IntrinsicSum Q s v u := by
  have up := bmag_part_data w data
  have down := bmag_part_data w (bnp_flip w data)
  have mag := bmag_size_data w data
  constructor
  · refine bk_sum w (bo_sum_data w down) (bo_sum_data w mag) ?_ left right cost
    intro _ _ _ _ _ _
    refine bk_sum w down mag ?_
    intro i _ _ _ hi ni ix iy ia
    obtain ⟨x,read⟩ := data.1 i hi ni
    exact (bmag_parts w data hi ni read ix iy).2 _ ia
  exact fun _ read => bk_sum w (bo_sum_data w down) (bo_sum_data w up)
    (fun _ _ _ _ _ _ => bk_sum w down up
      (fun _ _ _ _ hi ni ix iz iy => (bmag_parts w data hi ni ix iy iz).1)) read right left

/-- The loss from taking the absolute value after summation
    dominates the earlier absolute total on this same row. -/
theorem bcl_save (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (flip : BClFlip Q e o F d) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (dn : am_mul Q e o d n m)
    (cost : BOTotal Q e o (BSmSize Q e o F) n a)
    (full : BOTotal Q e o (BSmSize Q e o F) m b)
    (abs : BSmSize Q e o (BOTotal Q e o F) m x) :
    ∃ c, rc_count Q e o c ∧ IntrinsicSum Q x c b ∧ Within Q e o a c := by
  have hm := count_mul w hd hn dn
  have nm := aq_live w dn nd nn
  have le := divisor_within w hn nm ⟨d,hd,aq_comm w dn (cd_axis w hn)⟩
  have up := bmag_part_data w data
  have down := bmag_part_data w (bnp_flip w data)
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,left⟩ := (bo_sum_data w (bo_sum_data w up)).1 n hn nn
  obtain ⟨v,right⟩ := (bo_sum_data w (bo_sum_data w down)).1 n hn nn
  obtain ⟨U',one⟩ := (bo_sum_data w (bo_sum_data w up)).1 m hm nm
  obtain ⟨V',two⟩ := (bo_sum_data w (bo_sum_data w down)).1 m hm nm
  have uv := (bcl_parts w data left right cost).1
  obtain ⟨_,s,read,sign⟩ := abs
  obtain ⟨UV,signed⟩ := bcl_parts w data one two full
  have sv := signed s read
  have uu := bsz_flat_mono w (bo_sum_data w up)
    (fun _ _ _ _ scan => (biv_seen w scan (fun _ _ _ _ _ => bnp_count w)).1) hn hm le left one
  have vv := bsz_flat_mono w (bo_sum_data w down)
    (fun _ _ _ _ scan => (biv_seen w scan (fun _ _ _ _ _ => bnp_count w)).1) hn hm le right two
  rcases sign with sx|xs
  · have cross : Within Q e o u V' := by
      refine bcl_double w up down (fun _ _ _ _ => bnp_count w) hd nd ?_ dn left two
      intro i j a b hi ni di ia jb
      obtain ⟨_,iy⟩ := down.1 i hi ni
      obtain ⟨_,ju⟩ := up.1 j (count_mul w hd hi di) (aq_live w di nd ni)
      exact (bcl_pair w data hd nd flip hi ni di ia iy ju jb).1
    obtain ⟨k,hk,vk⟩ := vv.2
    have hv := count_add w vv.1 hk vk
    obtain ⟨c,cc⟩ := plus V' V'
    exact ⟨c,count_add w hv hv cc,
      (ag_rows w sx am_refl am_refl).mp (az_rotate w sv cc UV),
      bds_harmonic_add w cross vv.2 uv cc⟩
  have cross : Within Q e o v U' := by
    refine bcl_double w down up (fun _ _ _ _ => bnp_count w) hd nd ?_ dn right one
    intro i j a b hi ni di ia jb
    obtain ⟨_,ix⟩ := up.1 i hi ni
    obtain ⟨_,jv⟩ := down.1 j (count_mul w hd hi di) (aq_live w di nd ni)
    exact (bcl_pair w data hd nd flip hi ni di ix ia jb jv).2
  obtain ⟨k,hk,uk⟩ := uu.2
  have hu := count_add w uu.1 hk uk
  obtain ⟨c,cc⟩ := plus U' U'
  have xu := az_rotate w xs sv ((an_group w).reversible.toProbeSum.zero (ra_origin w) V').1
  exact ⟨c,count_add w hu hu cc,az_rotate w xu cc (an_swap w UV),
    bds_harmonic_add w uu.2 cross uv cc⟩

#print axioms bcl_parts
#print axioms bcl_save
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
