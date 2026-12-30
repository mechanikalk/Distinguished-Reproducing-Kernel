import BHwCut
import BHwGrowth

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

/-- One nonzero scan has a nonzero summand, even with the filter.
    This proof extracts the witness without deciding an unbounded search. -/
theorem bhw_take (w : rw_marked Q e o f M D P)
    (scan : BOScan Q e o F d n x) (nx : ¬ SameRow Q x o) :
    ∃ p l, F p l ∧ ¬ SameRow Q l o := by
  refine scan (fun _ a => ¬ SameRow Q a o → ∃ p l, F p l ∧ ¬ SameRow Q l o)
    (fun _ _ _ ao na => (na ao).elim) ?_ nx
  rintro _ b u v _ prev _ (⟨_,l,bl,ul⟩|⟨_,uv⟩) nv
  · rcases hs_row_cases w l o with lo|nl
    · exact prev (fun uo => nv (am_trans (am_rev ((rc_add_zero w lo).mp ul)) uo))
    exact ⟨b,l,bl,nl⟩
  exact prev (fun uo => nv (am_trans (am_rev uv) uo))

/-- The entire change after the next pass is the sum of the marked
    prime contributions, counted once per multiple. -/
theorem bhw_split (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (hn : rc_count Q e o n)
    (full : BOTotal Q e o (BODiv Q e o G) n x)
    (rest : BOTotal Q e o (BODiv Q e o (BHwCut Q e o A B h d i G)) n y)
    (hits : BOTotal Q e o (BODiv Q e o (BHwLoss Q e o A B h d)) n v) :
    IntrinsicSum Q x v y ∧ rc_count Q e o v := by
  have src := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have mid := bhw_data w hA hB mask nh prime
  obtain ⟨dst,add⟩ := bhw_rows w hA hB mask nh prime path
  have pos : ∀ p l, rc_count Q e o p → ¬ SameRow Q p o →
      BHwLoss Q e o A B h d p l → rc_count Q e o l := fun _ _ _ _ => bhw_count
  exact ⟨bpg_total_add w (bo_repeat_data w src) (bo_repeat_data w mid)
    (bo_repeat_data w dst) (bpg_div_add w src mid dst add) n x v y hn full hits rest,
    bsz_div_scan w (fun _ _ _ _ => bsz_div_scan w
      (fun _ _ _ _ => bsz_div_scan w pos)) hits⟩

/-- Any disagreement, at one endpoint and one depth, gives a first
    direction for the original equation. -/
theorem bhw_detect (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) (hn : rc_count Q e o n)
    (full : BOTotal Q e o (BODiv Q e o G) n x)
    (rest : BOTotal Q e o (BODiv Q e o (BHwCut Q e o A B h d i G)) n y)
    (diff : ¬ SameRow Q x y) : BUIndependent Q e o A B e := by
  obtain ⟨v,hits⟩ := bo_exists w (bo_sum_data w
    (bo_repeat_data w (bhw_data w hA hB mask nh prime))) (rc_null am_refl) hn
  have sum := (bhw_split w hA hB mask nh prime path hn full rest hits).1
  obtain ⟨_,_,scan,nonzero⟩ := bhw_take w hits (fun vo => diff ((rc_add_zero w vo).mp sum))
  obtain ⟨_,_,pass,nz⟩ := bhw_take w scan nonzero
  obtain ⟨_,_,loss,nl⟩ := bhw_take w pass nz
  exact bhw_first w hA hB two prime loss nl

#print axioms bhw_take
#print axioms bhw_split
#print axioms bhw_detect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
