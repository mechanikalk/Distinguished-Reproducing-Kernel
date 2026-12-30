import BHwSplit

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
variable {E₀ : X → Prop}

/-- Compare the two actual scans. One bound works simultaneously
    at all depths, on every sufficiently late positive endpoint. -/
def BHwGap (Q : X → X → Prop) (e o A B h d : X) : Prop :=
  ∀ k, rc_count Q e o k → ∃ b, rc_count Q e o b ∧
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    ∀ n x y u v z, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      BOTotal Q e o (BODiv Q e o G) n x →
      BOTotal Q e o (BODiv Q e o (BHwCut Q e o A B h d i G)) n y →
      BOTotal Q e o (BODiv Q e o (BPgUnit Q e o h)) n u →
      am_mul Q e o k u v → IntrinsicSum Q x v z → Smaller Q e o z y

theorem bhw_gap (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (ind : BUIndependent Q e o A B e) : BHwGap Q e o A B h d := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have plus := (an_group w).reversible.toProbeSum.total
  intro k hk
  obtain ⟨l,ke⟩ := plus k e
  have hl := rc_succ hk ke
  obtain ⟨a,ha,large⟩ := bhw_growth w hA hB mask nh two prime ind hl
  obtain ⟨c,hc,grow⟩ := bpg_growth w hh nh (count_one w)
  obtain ⟨b,hb,ab,cb⟩ := bzk_gather w ha hc
  refine ⟨b,hb,?_⟩
  intro i G path n x y u v z hn nn bn full rest unit ku xv
  obtain ⟨q,hq,sq⟩ := cd_mul w hn hn
  have qu := grow n u q q hn (within_trans w cb bn) unit sq am_one_left
  obtain ⟨m,hits⟩ := bo_exists w (bo_sum_data w
    (bo_repeat_data w (bhw_data w hA hB mask nh prime))) (rc_null am_refl) hn
  have xm := (bhw_split w hA hB mask nh prime path hn full rest hits).1
  obtain ⟨r,lu,_⟩ := am_total w (cd_axis w hl) u
  have rm := large n u m r hn (within_trans w ab bn) unit hits lu
  have vu := ad_right w (an_group w) ke ku am_one_left lu
  obtain ⟨s,zq⟩ := plus z q
  obtain ⟨t,zu⟩ := plus z u
  have xr := az_rotate w xv vu zu
  exact bh_up w ⟨q,hq,aq_live w sq nn nn,zq⟩ (within_trans w
    (bds_harmonic_add w (bo_inside w) qu zq zu) (bds_harmonic_add w (bo_inside w) rm xr xm))

/-- At any prescribed layer, a single discrepancy suffices. Conversely
    one independent direction forces the full uniform separation. -/
theorem bhw_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    (BUIndependent Q e o A B e ↔ BHwGap Q e o A B h d) ∧
    (BUIndependent Q e o A B e ↔ ∃ n x y, rc_count Q e o n ∧
      BOTotal Q e o (BODiv Q e o G) n x ∧
      BOTotal Q e o (BODiv Q e o (BHwCut Q e o A B h d i G)) n y ∧ ¬ SameRow Q x y) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have dst := (bhw_rows w hA hB mask nh prime path).1
  have ho : rc_count Q e o o := rc_null am_refl
  have witness : BHwGap Q e o A B h d → ∃ n x y, rc_count Q e o n ∧
      BOTotal Q e o (BODiv Q e o G) n x ∧
      BOTotal Q e o (BODiv Q e o (BHwCut Q e o A B h d i G)) n y ∧ ¬ SameRow Q x y := by
    intro gap
    obtain ⟨b,hb,late⟩ := gap o ho
    obtain ⟨n,bn⟩ := (an_group w).reversible.toProbeSum.total b e
    have hn := rc_succ hb bn
    obtain ⟨x,full⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w src)) ho hn
    obtain ⟨y,rest⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w dst)) ho hn
    obtain ⟨u,unit⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w (bpg_unit w hh))) ho hn
    have lt := late i G path n x y u o x hn (roc_live w hb bn) ⟨e,count_one w,bn⟩ full rest
      unit am_zero_left ((rc_add_zero w am_refl).mpr am_refl)
    exact ⟨n,x,y,hn,full,rest,fun xy => read_no_back w lt
      ⟨o,ho,(rc_add_zero w am_refl).mpr (am_rev xy)⟩⟩
  have force := bhw_gap w hA hB mask nh two prime
  refine ⟨⟨force,?_⟩,⟨fun ind => witness (force ind),?_⟩⟩
  · intro gap
    obtain ⟨_,_,_,hn,full,rest,diff⟩ := witness gap
    exact bhw_detect w hA hB mask nh two prime path hn full rest diff
  rintro ⟨_,_,_,hn,full,rest,diff⟩
  exact bhw_detect w hA hB mask nh two prime path hn full rest diff

#print axioms BHwGap
#print axioms bhw_gap
#print axioms bhw_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
