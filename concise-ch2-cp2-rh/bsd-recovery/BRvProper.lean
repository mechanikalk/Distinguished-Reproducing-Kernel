import BRvScale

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

/-- A first unit double total and two successes force an actual negative
    double total strictly after that unit, with no sign hypothesis. -/
theorem brv_negative (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (first : BInFirst Q e o (BOTotal Q e o G) r)
    (thin : BOThin Q e o G) (next : BOThin Q e o (BODiv Q e o G)) :
    ∃ n v, rc_count Q e o n ∧ Smaller Q e o r n ∧
      BOTotal Q e o G n v ∧ Smaller Q e o v o := by
  have sums := bo_sum_data w (bo_sum_data w data)
  obtain ⟨x,rx⟩ := sums.1 r hr nr
  have ne : ¬ SameRow Q o x := fun ox => am_one_live w (am_rev (am_trans ox (first.2 x rx)))
  obtain ⟨n,_,v,b,hn,nn,_,nv,prod,g,hg,ng,vg⟩ :=
    brv_cross w data data thin next (bcn_adjacent w data thin next)
      (.inl (rc_null am_refl)) hr nr rx rx am_zero_left ne
  have neg := (ag_rows w am_refl am_refl ((am_zero w prod).mpr (.inl am_refl))).mp vg
  rcases bds_bound w (.inl hn) hr with rn|⟨d,hd,nd⟩
  · exact ⟨n,v,hn,rn,nv,g,hg,ng,neg⟩
  have hv : rc_count Q e o v := by
    rcases hs_row_cases w d o with eq|miss
    · obtain ⟨y,ry⟩ := sums.1 r hr nr
      have vy := sums.2.2 n r v y hn nn ((rc_add_zero w eq).mp nd) nv ry
      exact count_move w (count_one w) (am_rev (am_trans vy (first.2 y ry)))
    exact rc_null (first.1 n v hn nn ⟨d,hd,miss,nd⟩ nv)
  exact (ng (ro_proper w (roc_nonnegative w hv) (roc_nonnegative w hg) neg).2).elim

/-- Apply the sign test to the actual i-th proper divisor scan.
    Its first unit is at 2^i. The negative remainder must exceed the
    entire accumulated contribution from stopped paths at some later N. -/
theorem brv_proper (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e p) (prime : CountPrime Q e o p)
    (src : BOData Q e o F) (unit : F e e)
    (path : BInStack Q e o F i G) (pow : rpow_at Q e o p i r) (ij : IntrinsicSum Q i e j)
    (prev : ∀ l, rc_count Q e o l → Within Q e o l j → BOFades Q e o F l) :
    ∃ n v, rc_count Q e o n ∧ Smaller Q e o r n ∧ BOTotal Q e o G n v ∧
      Smaller Q e o v o ∧ ∀ W, BInStack Q e o (BAOnes Q e) i W →
        ∃ x y, BOTotal Q e o (BSzKeep Q e o W W) n x ∧
          BOTotal Q e o (BSzRest Q e o W G) n y ∧ IntrinsicSum Q x y v := by
  obtain ⟨hi,data⟩ := bin_layer w src path
  have lim : Within Q e o i j := ⟨e,count_one w,ij⟩
  have thin := (bin_fade w src path (by
    rintro l hl ⟨a,ha,_,la⟩
    exact prev l hl (within_trans w ⟨a,ha,la⟩ lim))).mpr (prev i hi lim)
  have fade := (bin_fade_shift w src path (count_one w) ij
    (by rintro l hl ⟨a,ha,_,la⟩; exact prev l hl ⟨a,ha,la⟩)).mpr (prev j (rc_succ hi ij) (bo_inside w))
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have next := (bo_replace w data data (fun n _ _ hn nn => data.2.2 n n _ _ hn nn am_refl)
    (bo_more (bo_begin am_refl) step) am_refl).mp fade
  obtain ⟨n,v,hn,rn,nv,neg⟩ := brv_negative w data (bmo_count w prime.1 pow)
    (bmo_live w (ri_two_live w two) pow) (bin_threshold w two prime src unit path pow).2 thin next
  refine ⟨n,v,hn,rn,nv,neg,?_⟩
  intro W states
  have weights := (bin_layer w (ba_ones w) states).2
  obtain ⟨x,nx⟩ := bo_exists w (bo_sum_data w (bsz_keep w weights weights)) (rc_null am_refl) hn
  obtain ⟨y,ny⟩ := bo_exists w (bo_sum_data w (bsz_rest w weights data)) (rc_null am_refl) hn
  exact ⟨x,y,nx,ny,bsz_totals w weights data nx ny nv⟩

#print axioms brv_negative
#print axioms brv_proper
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
