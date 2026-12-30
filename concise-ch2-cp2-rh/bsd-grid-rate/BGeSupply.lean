import BGeAdvance
import BGeScan
import BGeUnit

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

/-- For every fixed set of primes, compare two successive rates with
    the count of positions avoiding those primes in one period. -/
theorem bge_supply (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (scan : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m) :
    BGePair Q e o t m G := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have one := bk_unit w (bu_start am_refl am_refl) path
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  have next := bk_unit w (bu_start am_refl am_refl) (bo_more path ij)
  refine count_prime_induction w ht nt (fun s =>
    ∀ x, BOScan Q e o (BSpRough Q e o s (BAOnes Q e)) o s x → BGePair Q e o s x G) ?_ ?_ m scan
  · intro s se x read
    have hs := count_move w (count_one w) (am_rev se)
    have ns := fun so => am_one_live w (am_trans (am_rev se) so)
    have xe := bge_scan_one w hs ns read se
    exact ⟨e,e,e,e,count_one w,am_one_live w,count_one w,am_one_live w,
      am_move w am_one_left (am_rev se) am_refl am_refl,
      am_move w am_one_left (am_rev xe) am_refl am_refl,
      bge_unit w data one hs se,bge_unit w (bo_repeat_data w data) next hs se⟩
  intro p s q hp hs ns prev ps n read
  obtain ⟨x,old⟩ := bo_exists w (bsp_rough_data w (ba_ones w) hs ns) (rc_null am_refl) hs
  have hx := (bge_scan w hs ns old).1
  have step := bop_density w hp hs ns ps old read
  rcases cd_decide w hp.1 hs with hit|miss
  · exact bge_dup w data hs hx hp ps (step.1 hit) hit (prev x old)
  obtain ⟨d,hd,de⟩ := (rc_cases hp.1).resolve_left hp.2.1
  exact bge_advance w hA hB mask path hs hx hp ps hd de (step.2 miss d de) miss (prev x old)

/-- Choose one finite set before the equation and the pass. On that
    set the next contribution is at least k times the previous one. -/
theorem bge_every (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ∃ t m v, rc_count Q e o t ∧ ¬ SameRow Q t o ∧ rc_count Q e o m ∧ ¬ SameRow Q m o ∧
      BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o t m ∧
      am_mul Q e o k m v ∧ Within Q e o v t ∧
      ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h →
        ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → BGePair Q e o t m G := by
  obtain ⟨t,m,v,ht,nt,scan,km,bound⟩ := bge_sparse w hk
  obtain ⟨hm,nm⟩ := bge_scan w ht nt scan
  exact ⟨t,m,v,ht,nt,hm,nm,scan,km,bound,fun _ _ _ hA hB mask _ _ path =>
    bge_supply w hA hB mask path ht nt scan⟩

#print axioms bge_supply
#print axioms bge_every
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
