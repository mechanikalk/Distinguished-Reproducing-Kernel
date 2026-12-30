import BYxSplit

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

/-- Independence under restriction, exchange and arbitrary splits.
    The intersections are on the entire families closed under lines. -/
def BYxCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ C r, BUClosed Q e o A B C → BULive Q e o A B r →
      (BUFree Q e o A B C r ↔ BUFree Q e o A B (fun _ => False) r ∧
        ∀ x, BUSpan Q e o A B (fun _ => False) r x → ¬ C x) ∧
      (BUFree Q e o A B C r → ∀ y, BUSpan Q e o A B C r y → ¬ C y →
        ∃ x, BUSpan Q e o A B (fun _ => False) r x ∧ BYsNear Q e o A B C x y ∧
          ∀ z, BUSpan Q e o A B (fun _ => False) r z →
            BYsNear Q e o A B C z y → SameRow Q x z)) ∧
    (∀ C x r, BUClosed Q e o A B C → BULive Q e o A B x → BULive Q e o A B r →
      ((BUFree Q e o A B C x ∧ BUFree Q e o A B (BUSpan Q e o A B C x) r) ↔
        BUFree Q e o A B C x ∧ BUFree Q e o A B C r ∧
        ∀ t, C t ↔ BUSpan Q e o A B C x t ∧ BUSpan Q e o A B C r t) ∧
      (BUFree Q e o A B C x → BUFree Q e o A B (BUSpan Q e o A B C x) r →
        BUFree Q e o A B C r ∧ BUFree Q e o A B (BUSpan Q e o A B C r) x) ∧
      ∀ y, BUSpan Q e o A B (BUSpan Q e o A B C x) r y ↔
        BUSpan Q e o A B (BUSpan Q e o A B C r) x y) ∧
    (∀ i j k C H, BUChain Q e o A B i C → BUChain Q e o A B j H →
      (∀ t, H t → ¬ C t) → IntrinsicSum Q i j k →
      ∃ T, BUChain Q e o A B k T ∧ (∀ t, C t → T t) ∧ (∀ t, H t → T t) ∧
        ∀ V, BUClosed Q e o A B V → (∀ t, C t → V t) → (∀ t, H t → V t) →
          ∀ t, T t → V t) ∧
    ∀ i j k C, rc_count Q e o i → rc_count Q e o j → IntrinsicSum Q i j k →
      BUChain Q e o A B k C →
      ∃ T U, BUChain Q e o A B i T ∧ BUChain Q e o A B j U ∧
        (∀ x, U x → ¬ T x) ∧ (∀ t, T t → C t) ∧ (∀ t, U t → C t) ∧
        ∀ V, BUClosed Q e o A B V → (∀ t, T t → V t) → (∀ t, U t → V t) →
          ∀ t, C t → V t

theorem byx_core (w : rw_marked Q e o f M D P) : BYxCore Q e o := by
  intro A B h hA hB mask nh
  refine ⟨?_,?_,fun _ _ _ _ _ => byx_add w hA hB mask nh,
    fun _ _ _ _ => byx_split w hA hB mask nh⟩
  · intro C r closed live
    have iff' := byx_free w hA hB mask nh closed live
    exact ⟨iff',fun free _ => byx_coordinate w hA hB closed live (iff'.mp free).2⟩
  intro C x r closed lx lr
  exact ⟨byx_pair w hA hB mask nh closed lx lr,byx_exchange w hA hB mask nh closed lx lr,
    fun _ => byx_commute⟩

#print axioms BYxCore
#print axioms byx_core
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
