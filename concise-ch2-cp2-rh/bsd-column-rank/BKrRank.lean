import BKrGap
import BKrAcross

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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A single strict comparison forces a first direction. A first
    direction gives strict comparisons against every fixed multiple
    of the signed increment, eventually at all positive endpoints. -/
theorem bkr_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (out : BOData Q e o H)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (hk : rc_count Q e o k) (band : BKrBand Q e o G H t g k) :
    (BUIndependent Q e o A B e ↔ ∃ n y z, rc_count Q e o n ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n z ∧
      Smaller Q e o y z) ∧
    (BUIndependent Q e o A B e ↔ ∀ m, rc_count Q e o m →
    ∃ b, rc_count Q e o b ∧ ∀ n x y z u v q, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n z →
      IntrinsicSum Q x u y → am_mul Q e o m u v → IntrinsicSum Q x v q → Smaller Q e o q z) := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  have src := bnp_only w (bsp_rough_data w data ht nt)
  have dst := bnp_only w (bsp_rough_data w (bo_repeat_data w out) ht nt)
  have ho : rc_count Q e o o := rc_null am_refl
  have fromOne : (∃ n y z, rc_count Q e o n ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n z ∧
      Smaller Q e o y z) → BUIndependent Q e o A B e := by
    rintro ⟨n,y,z,hn,last,marked,yz⟩
    obtain ⟨x,first⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w src)) ho hn
    have xy := bkr_increase w data out ht nt hg ng band hn first last
    exact bkr_take w hA hB mask nh two prime path ht nt hn first marked (bh_then w xy yz)
  have atOne : (∀ m, rc_count Q e o m →
    ∃ b, rc_count Q e o b ∧ ∀ n x y z u v q, rc_count Q e o n → ¬ SameRow Q n o →
      Within Q e o b n →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t G))) n x →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y →
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n z →
      IntrinsicSum Q x u y → am_mul Q e o m u v → IntrinsicSum Q x v q → Smaller Q e o q z) → ∃ n y z, rc_count Q e o n ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o H)))) n y ∧
      BOTotal Q e o (BODiv Q e o (BNpOnly Q e o (BSpRough Q e o t (BHwCut Q e o A B h d i G)))) n z ∧
      Smaller Q e o y z := by
    intro gap
    obtain ⟨b,hb,late⟩ := gap e (count_one w)
    obtain ⟨n,bn⟩ := (an_group w).reversible.toProbeSum.total b e
    have hn := rc_succ hb bn
    obtain ⟨x,first⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w src)) ho hn
    obtain ⟨y,last⟩ := bo_exists w (bo_sum_data w (bo_repeat_data w dst)) ho hn
    obtain ⟨z,marked⟩ := bkr_supply w hA hB mask nh prime path ht nt hn
    obtain ⟨u,xu⟩ := (an_group w).reversible.onto x y
    exact ⟨n,y,z,hn,last,marked,late n x y z u u y hn (roc_live w hb bn)
      ⟨e,count_one w,bn⟩ first last marked xu am_one_left xu⟩
  have forward := bkr_gap w hA hB mask nh two prime path ht nt hk band
  exact ⟨⟨fun ind => atOne (forward ind),fromOne⟩,⟨forward,fun test => fromOne (atOne test)⟩⟩

#print axioms bkr_rank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
