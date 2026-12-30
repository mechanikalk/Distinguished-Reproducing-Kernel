import BObBalance
import BObExact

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

/-- The second signed difference is exactly c times (2+i).
    Both products are multiples of every spacing through two. -/
theorem bob_head (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (two : IntrinsicSum Q e e r) (prime : CountPrime Q e o r)
    (hit : CountDvd Q e o r h) (edge : BObEdge Q e o G r c z) :
    ∃ y, IntrinsicSum Q r i y ∧ am_mul Q e o c y z := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have hr := prime.1
  have nr := prime.2.1
  have hc := (bob_valid w data hr nr edge).1
  obtain ⟨y,total⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hr
  obtain ⟨l,cost⟩ := bo_exists w (bmag_size_data w data) (rc_null am_refl) hr
  obtain ⟨u,cy,_⟩ := am_total w (cd_axis w hc) y
  obtain ⟨p,zp,a,ha,⟨b,hb,ab⟩,sign⟩ := bob_sum w data hr nr edge total cost cy
    (rc_null am_refl) (.inr ⟨am_refl,two⟩) am_zero_left
  have ao := (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hb) ab).1
  have po : SameRow Q p o := by
    rcases sign with pa|ap
    · exact am_trans pa ao
    exact (rc_add_zero w ao).mp (an_swap w ap)
  exact ⟨y,bob_two w hA hB mask path two prime hit total,
    am_move w cy am_refl am_refl (am_rev ((rc_add_zero w po).mp zp))⟩

/-- The length of every proposed chain is tested by this same
    signed difference. No new layer is chosen for the chain. -/
theorem bob_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (two : IntrinsicSum Q e e r) (prime : CountPrime Q e o r)
    (hit : CountDvd Q e o r h) (edge : BObEdge Q e o G r c z) :
    BUIndependent Q e o A B i ↔
      ∃ j C y, BUChain Q e o A B j C ∧ IntrinsicSum Q r j y ∧ am_mul Q e o c y z := by
  obtain ⟨x,ri,cx⟩ := bob_head w hA hB mask path two prime hit edge
  constructor
  · rintro ⟨C,chain⟩
    exact ⟨i,C,x,chain,ri,cx⟩
  rintro ⟨j,C,y,chain,rj,cy⟩
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have nc := (bob_valid w data prime.1 prime.2.1 edge).2.1
  have ji := (an_group w).cancel rj ri ((am_cancel w nc cy cx).mpr am_refl)
  exact ⟨C,bu_index w chain ji⟩

#print axioms bob_head
#print axioms bob_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
