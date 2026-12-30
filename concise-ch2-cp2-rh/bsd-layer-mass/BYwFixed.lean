import BYwBase
import BYwLift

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

theorem byw_keep (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (red : BSpRed Q e o (BUCoeff Q e o A B h) p) :
    ¬ CountDvd Q e o p h := by
  intro ph
  obtain ⟨j,d,y,pow,nj,dy,neg⟩ := red
  obtain ⟨_,a,pa,_,pd⟩ := (rpow_cases pow).resolve_left (fun h => nj h.1)
  have law := bu_law w hA hB ((bu_mask w hA hB).2 h mask).1
  exact blj_conflict w (rc_null (bu_omit w law hp ph ⟨a,bmo_count w hp.1 pa,pd⟩ dy)) neg

/-- At any prime, one negative entry on the
    original column entails negative values beyond every c·2^j
    on that very column at every depth. -/
theorem byw_fixed (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p)
    (two : IntrinsicSum Q e e b)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    (BSpRed Q e o (BUCoeff Q e o A B h) p ↔ BSpRed Q e o G p) ∧
    (BSpRed Q e o G p ↔ BYwRed Q e o b p G) := by
  have src := (bu_reading w hA hB mask).1
  have unit : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have strong : BSpRed Q e o (BUCoeff Q e o A B h) p → BYwRed Q e o b p G := by
    intro red
    have keep := byw_keep w hA hB mask hp red
    have hb := rc_succ (count_one w) two
    obtain ⟨q,_,four⟩ := cd_mul w hb hb
    have gt := byw_gt_four w hA hB mask hp keep two four
    exact byw_lift w hA hB mask hp keep two path (byw_base w hA hB mask hp keep two four gt red)
  have up := fun hit => bsp_earlier w src unit hp path hit
  have down := fun hit => byw_red (b := b) (p := p) w (bo_layer w src path).2 (bk_unit w unit path) hit
  exact ⟨⟨fun hit => down (strong hit),up⟩,⟨fun hit => strong (up hit),down⟩⟩

#print axioms byw_keep
#print axioms byw_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
