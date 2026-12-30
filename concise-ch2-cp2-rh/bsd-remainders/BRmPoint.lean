import BSmReturn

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

/-- Compare the first sum to the triangle at the same index.
    A single allowance c i covers the finite initial segment. -/
theorem brm_point (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (thin : BCrSmall Q e o G)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ c, rc_count Q e o c ∧ ∀ i j a b x y z, rc_count Q e o i →
      SameRow Q i j → BOScan Q e o G o i a →
      BOTotal Q e o (BAOnes Q e) j b → am_mul Q e o k a x → am_mul Q e o c i y →
      IntrinsicSum Q b y z → Box Q e o x z := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨d,two⟩ := plus e e
  have hd := rc_succ (count_one w) two
  have nd := ri_two_live w two
  obtain ⟨m,hm,dk⟩ := cd_mul w hd hk
  obtain ⟨l,hl,late⟩ := thin m hm (aq_live w dk nd nk)
  have sums := bo_sum_data w data
  obtain ⟨r,hr,early⟩ := bds_finite w sums hl
  obtain ⟨c,hc,kr⟩ := cd_mul w hk hr
  refine ⟨c,hc,?_⟩
  intro i j a b x y z hi ij hit tri ka cq by'
  have hb := (biv_seen w tri (fun _ _ ht _ _ read =>
    count_move w ht (am_rev (ba_triangle_scan w read)))).1
  have hy := count_mul w hc hi cq
  rcases hs_row_cases w i o with io|ni
  · exact ⟨o,rc_null am_refl,⟨z,count_add w hb hy by',
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) z).1⟩,
      .inl ((am_zero w ka).mpr (.inr (bk_empty w io hit)))⟩
  obtain ⟨s,hs,is'|ls⟩ := rc_distance w hi hl
  · have cy := be_mono w hc (be_pos w hi ni)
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

#print axioms brm_point
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
