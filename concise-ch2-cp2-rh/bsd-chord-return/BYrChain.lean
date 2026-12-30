import BYrFree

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

/-- The test applies to every challenger outside the old family.
    Each such challenger has a nonzero ordinate and an output
    of its own tangent still outside that family. -/
theorem byr_every (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (closed : BUClosed Q e o A B C) (pt : BULive Q e o A B r)
    (free : BUFree Q e o A B C r) (got : BUSpan Q e o A B C r x) (cx : ¬ C x) :
    (∀ u, BUPoint Q e o A B x u → ¬ SameRow Q u o) ∧
    (∀ z, BULine Q e o A B x x z → ¬ C z ∧ BUFree Q e o A B C z) ∧
    ∃ z, BULine Q e o A B x x z ∧ BUSpan Q e o A B C r z ∧ ¬ C z := by
  have span := bu_span w closed pt
  obtain ⟨u,hit⟩ := span.1 x got
  have fresh := bu_replace free got cx
  have nz := fun u => byr_live (ρ := u) w hA hB mask nh closed fresh
  have out := fun z (line : BULine Q e o A B x x z) (cz : C z) =>
    byr_stop w hA hB mask nh closed hit fresh (.inr ⟨z,cz,line⟩)
  obtain ⟨z,_,_,_,_,_,line,_⟩ := bpo_tangent_line w hA hB hit (nz u hit)
  exact ⟨nz,fun z l => ⟨out z l,bu_replace free (span.2.2 x x z got got l) (out z l)⟩,
    z,line,span.2.2 x x z got got line,out z line⟩

/-- A zero ordinate cannot occur anywhere in an independent chain. -/
theorem byr_chain (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (chain : BUChain Q e o A B s C) :
    ∀ x y, C x → BUPoint Q e o A B x y → ¬ SameRow Q y o := by
  refine (chain (fun _ H => BUClosed Q e o A B H ∧
    ∀ x y, H x → BUPoint Q e o A B x y → ¬ SameRow Q y o) ?_ ?_).2
  · exact fun _ _ => ⟨⟨fun _ h => h.elim,fun _ _ h _ => h,fun _ _ _ h _ _ => h⟩,
      fun _ _ h => h.elim⟩
  rintro _ _ H r ⟨closed,old⟩ _ pt free
  refine ⟨bu_span w closed pt,?_⟩
  intro x y got hit zero
  have cx : ¬ H x := fun hx => old x y hx hit zero
  exact (byr_every w hA hB mask nh closed pt free got cx).1 y hit zero

#print axioms byr_every
#print axioms byr_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
