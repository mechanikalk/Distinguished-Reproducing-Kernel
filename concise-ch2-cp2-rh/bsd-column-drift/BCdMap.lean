import BCdAtPower
import BCdScale
import BWySum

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

/-- Use a single reading of the endpoint weight in all four products. -/
theorem bcd_map (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hg : rc_count Q e o g) (good : BCdGood Q e o A B h G t g)
    (hl : rc_count Q e o l) (lg : am_mul Q e o l g k)
    (hn : rc_count Q e o n)
    (cover : ∀ p, CountPrime Q e o p → Within Q e o p n →
      ∀ N, BUCount Q e o A B p N → ¬ SameRow Q N o → CountDvd Q e o N l)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mn : Within Q e o m n)
    (left : BCdScale Q e o k (BLAt Q e o (BAOnes Q e) (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G))) n) m β)
    (right : BWySum Q (BWySum Q (BCdScale Q e o k (BLAt Q e o (BAOnes Q e) (BNpOnly Q e o (BSpRough Q e o t G)) n))
      (BCdScale Q e o l (BLAt Q e o (BAOnes Q e) (BPgUnit Q e o t) n)))
      (BLAt Q e o (BAOnes Q e) (BCdCredit Q e o A B G t l k) n) m z) :
    Within Q e o z β ∨ ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Within Q e o d n ∧
      BWsNext Q e o m d ∧ ∀ a x y r, BLAt Q e o (BAOnes Q e) (BCdCredit Q e o A B G t l k) n d a →
        am_mul Q e o e β x → am_mul Q e o e z y → IntrinsicSum Q x a r → Within Q e o y r := by
  obtain ⟨θ,⟨c,s,mc,wt,cs⟩,kb⟩ := left
  obtain ⟨δ,ι,⟨α,γ,⟨η,⟨b,r,mb,wr,br⟩,ka⟩,⟨κ,⟨j,q,unit,wq,jq⟩,ll⟩,sum⟩,
    ⟨v,u,new,wu,vu⟩,more⟩ := right
  have same := fun a => (bk_at_data w (ba_ones w) hn).2.2 m m a s hm nm am_refl
  have rs := same r wr wt
  have qs := same q wq wt
  have us := same u wu wt
  have axis := cd_axis w (bcd_spacing_count w hn hm nm wt)
  have sb := aq_comm w (am_move w br am_refl rs am_refl) axis
  have sc := aq_comm w cs axis
  have sv := aq_comm w (am_move w vu am_refl us am_refl) axis
  have sj := aq_comm w (am_move w jq am_refl qs am_refl) axis
  exact bcd_at_power w hA hB mask path ht nt hg good hl lg hn cover hm nm mn wt mb mc unit new sb sc sv sj ka kb ll sum more

#print axioms bcd_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
