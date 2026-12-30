import BKrAtPower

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

theorem bkr_map (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (ij : IntrinsicSum Q i e j)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (ha : rc_count Q e o a) (as' : IntrinsicSum Q a e s)
    (good : BKrGood Q e o h G j a s t)
    (ss : IntrinsicSum Q s s μ) (Ss : IntrinsicSum Q μ s ν) (Te : IntrinsicSum Q ν e k)
    (hl : rc_count Q e o l) (lk : am_mul Q e o l k g)
    (hn : rc_count Q e o n)
    (cover : ∀ p, CountPrime Q e o p → Within Q e o p n →
      ∀ N, BUCount Q e o A B p N → ¬ SameRow Q N o → CountDvd Q e o N l)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (mn : Within Q e o m n)
    (left : BWySum Q (BCdScale Q e o l (BLAt Q e o (BAOnes Q e) (BNpOnly Q e o (BSpRough Q e o t G)) n))
      (BCdScale Q e o g (BLAt Q e o (BAOnes Q e) (BPgUnit Q e o t) n)) m δ)
    (right : BWySum Q (BCdScale Q e o l (BLAt Q e o (BAOnes Q e) (BNpOnly Q e o (BSpRough Q e o t (BODiv Q e o G))) n))
      (BLAt Q e o (BAOnes Q e) (BKrCredit Q e o A B G r t l) n) m z) :
    Within Q e o z δ ∨ ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Within Q e o d n ∧
      BWsNext Q e o m d ∧ ∀ a x y r', BLAt Q e o (BAOnes Q e) (BKrCredit Q e o A B G r t l) n d a →
        am_mul Q e o e δ x → am_mul Q e o e z y → IntrinsicSum Q x a r' → Within Q e o y r' := by
  obtain ⟨α,γ,⟨η,⟨b,r₁,mb,wr,br⟩,la⟩,⟨κ,⟨k₁,q,unit,wq,jq⟩,gg⟩,sum⟩ := left
  obtain ⟨β,ι,⟨θ,⟨c,x₁,mc,wt,cs⟩,lb⟩,⟨v,u,new,wu,vu⟩,more⟩ := right
  have same := fun a' => (bk_at_data w (ba_ones w) hn).2.2 m m a' x₁ hm nm am_refl
  have rs := same r₁ wr wt
  have qs := same q wq wt
  have us := same u wu wt
  have axis := cd_axis w (bcd_spacing_count w hn hm nm wt)
  have sb := aq_comm w (am_move w br am_refl rs am_refl) axis
  have sc := aq_comm w cs axis
  have sv := aq_comm w (am_move w vu am_refl us am_refl) axis
  have sj := aq_comm w (am_move w jq am_refl qs am_refl) axis
  exact bkr_at_power w hA hB mask path hr cut ij ht nt ha as' good ss Ss Te hl lk hn cover hm nm mn wt mb mc unit new sb sc sv sj la lb gg sum more

#print axioms bkr_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
