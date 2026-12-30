import BXqSpan
import BLjJoint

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

/-- Requiring both observations at the very same prime adds
    exactly one condition, independent of the depth. -/
theorem bxq_span (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (old : BUClosed Q e o A B C) (pt : BULive Q e o A B x) :
    BXqSpan Q e o A B h d C x ↔ BUFree Q e o A B C x ∧
      BXqSupply Q e o (BUCoeff Q e o A B h) := by
  constructor
  · intro test
    obtain ⟨obs,sign⟩ := bxq_out w mask two test
    exact ⟨bxw_drop w hA hB mask (bo_begin am_refl) obs,sign⟩
  rintro ⟨free,sign⟩
  exact bxq_inside w hA hB mask nh (bxw_below w hA hB mask nh old two prime pt free) sign

theorem bxq_rank (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (two : IntrinsicSum Q e e d) (prime : CountPrime Q e o d)
    (hj : rc_count Q e o j) (ji : IntrinsicSum Q j e i) :
    (∃ C x, BUChain Q e o A B j C ∧ BULive Q e o A B x ∧ BXqSpan Q e o A B h d C x) ↔
      BUIndependent Q e o A B i ∧ BXqSupply Q e o (BUCoeff Q e o A B h) := by
  constructor
  · rintro ⟨C,x,chain,pt,test⟩
    obtain ⟨free,sign⟩ := (bxq_span w hA hB mask nh two prime (bu_closed w chain).2 pt).mp test
    exact ⟨⟨_,bu_more chain ji pt free⟩,sign⟩
  rintro ⟨ind,sign⟩
  obtain ⟨C,x,chain,pt,step⟩ := (bu_advance w hj ji).mp ind
  have old := (bu_closed w chain).2
  exact ⟨C,x,chain,pt,(bxq_span w hA hB mask nh two prime old pt).mpr
    ⟨(bu_interval w old pt).mpr step,sign⟩⟩

/-- One bound at depth zero or fading anywhere supplies all the
    signs in the span test. Neither is taken as an input. -/
def BXqTogether (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∃ d, IntrinsicSum Q e e d ∧ CountPrime Q e o d ∧
      (∀ C x, BUClosed Q e o A B C → BULive Q e o A B x →
        (BXqSpan Q e o A B h d C x ↔ BUFree Q e o A B C x ∧
          BXqSupply Q e o (BUCoeff Q e o A B h))) ∧
      (∀ j i, rc_count Q e o j → IntrinsicSum Q j e i →
        ((∃ C x, BUChain Q e o A B j C ∧ BULive Q e o A B x ∧ BXqSpan Q e o A B h d C x) ↔
          BUIndependent Q e o A B i ∧ BXqSupply Q e o (BUCoeff Q e o A B h))) ∧
      (∀ k, rc_count Q e o k → BEAfter Q e o (BUCoeff Q e o A B h) e k →
        BXqSupply Q e o (BUCoeff Q e o A B h)) ∧
      ∀ s, BOFades Q e o (BUCoeff Q e o A B h) s → BXqSupply Q e o (BUCoeff Q e o A B h)

theorem bxq_together (w : rw_marked Q e o f M D P) : BXqTogether Q e o := by
  intro A B h hA hB mask nh
  obtain ⟨_,⟨d,two,prime,_⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have zero : rc_count Q e o o := rc_null am_refl
  refine ⟨d,two,prime,fun _ _ => bxq_span w hA hB mask nh two prime,
    fun _ _ => bxq_rank w hA hB mask nh two prime,?_,?_⟩
  · intro k hk bound t ht nt
    obtain ⟨p,hp,pt,_,_,_,red,_⟩ := bxq_bound w hA hB mask nh zero ht nt hk bound
    exact ⟨p,hp,pt,red⟩
  intro s fade t ht nt
  obtain ⟨p,hp,pt,_,⟨_,_,link⟩,pair⟩ :=
    blj_joint w hA hB mask nh zero fade (bxq_link w hA hB mask nh zero) ht nt
  exact ⟨p,hp,pt,link.1.mpr pair⟩

#print axioms bxq_span
#print axioms bxq_rank
#print axioms BXqTogether
#print axioms bxq_together
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
