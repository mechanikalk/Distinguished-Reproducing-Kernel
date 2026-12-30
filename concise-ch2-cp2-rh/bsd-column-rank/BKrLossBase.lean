import BHwSplit
import BCdAtPower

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

/-- Restrict all three entries to the same prime powers. If either
    filter removes an index, every entry at that index is zero. -/
theorem bkr_restrict (w : rw_marked Q e o f M D P) (add : BGeAdd Q e o F G H) :
    BGeAdd Q e o (BNpOnly Q e o (BSpRough Q e o t F))
      (BNpOnly Q e o (BSpRough Q e o t G)) (BNpOnly Q e o (BSpRough Q e o t H)) := by
  intro m x y z hm nm left mid right
  have zero : ¬ BNpPower Q e o m ∨ ¬ BSpAvoid Q e o t m → IntrinsicSum Q x y z :=
    fun skip => (rc_add_zero w (bcd_unused skip mid)).mpr
      (am_trans (bcd_unused skip left) (am_rev (bcd_unused skip right)))
  rcases left with ⟨pow,⟨no,_⟩|⟨keep,old⟩⟩|⟨no,_⟩
  · exact zero (.inr no)
  · have hit := ((mid.resolve_right (fun h => h.1 pow)).2.resolve_left (fun h => h.1 keep)).2
    have new := ((right.resolve_right (fun h => h.1 pow)).2.resolve_left (fun h => h.1 keep)).2
    exact add m x y z hm nm old hit new
  exact zero (.inl no)

/-- The two actual signed scans differ by the loss scan on exactly
    the retained powers, with the restriction before the last pass. -/
theorem bkr_loss_split (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hn : rc_count Q e o n)
    (first : BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x)
    (marked : BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n y) :
    ∃ v, BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwLoss Q e o A B h d)))) n v ∧
      IntrinsicSum Q x v y := by
  have orig := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨cut,add⟩ := bhw_rows w hA hB mask nh prime path
  have left := bnp_only w (bsp_rough_data w orig ht nt)
  have mid := bnp_only w (bsp_rough_data w (bhw_data w hA hB mask nh prime) ht nt)
  have right := bnp_only w (bsp_rough_data w cut ht nt)
  obtain ⟨v,hits⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w mid)) (rc_null am_refl) hn
  exact ⟨v,hits,bpg_total_add w (bo_repeat_data w left) (bo_repeat_data w mid)
    (bo_repeat_data w right) (bpg_div_add w left mid right (bkr_restrict w add))
      n x v y hn first hits marked⟩

theorem bkr_supply (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hn : rc_count Q e o n) :
    ∃ y, BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n y := by
  have cut := (bhw_rows w hA hB mask nh prime path).1
  have data := bnp_only w (bsp_rough_data w cut ht nt)
  exact bo_exists w (bo_sum_data w (bo_repeat_data w data)) (rc_null am_refl) hn

/-- A strict increase at a single endpoint forces an actual marked
    hit. Its pole gives the original first free direction. -/
theorem bkr_take (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (hn : rc_count Q e o n)
    (first : BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x)
    (marked : BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n y)
    (lt : Smaller Q e o x y) : BUIndependent Q e o A B e := by
  obtain ⟨v,hits,sum⟩ := bkr_loss_split w hA hB mask nh prime path ht nt hn first marked
  obtain ⟨l,_,nl,xl⟩ := lt
  have nv := fun vo => nl (am_trans ((an_group w).cancel xl sum am_refl) vo)
  obtain ⟨_,_,scan,nonzero⟩ := bhw_take w hits nv
  obtain ⟨_,_,pass,nz⟩ := bhw_take w scan nonzero
  obtain ⟨_,_,read,live⟩ := bhw_take w pass nz
  obtain ⟨_,loss⟩ := (read.resolve_right (fun miss => live miss.2)).2.resolve_left
    (fun miss => live miss.2)
  exact bhw_first w hA hB two prime loss live

#print axioms bkr_restrict
#print axioms bkr_loss_split
#print axioms bkr_supply
#print axioms bkr_take
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
