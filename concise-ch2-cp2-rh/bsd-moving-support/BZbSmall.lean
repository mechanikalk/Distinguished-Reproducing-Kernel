import BZbFixed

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

variable {a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ x₂ y₂ z₂ : X}
variable {F₄ G₄ H₄ : X → X → X → X → X → Prop}

variable {F₅ G₅ : X → X → X → X → X → X → Prop}

variable {C' D' t₁ s₁ i₁ j₁ u₁ v₁ : X}
variable {P₄ R₄ S₄ T₄ U₄ V₄ : X → X → X → X → X → Prop}

/-- Absorb one of finitely many primes into the fixed support before
    asking the induction hypothesis about the other j motions. -/
theorem bzb_small (w : rw_marked Q e o f M D P) (prior : BZbFixed Q e o G j)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (hN : rc_count Q e o N) :
    ∃ b, rc_count Q e o b ∧ ∀ p, CountPrime Q e o p → Within Q e o p N →
      ∀ a y z, CountLength Q e o a j → am_mul Q e o p a y → am_mul Q e o t y z →
        BZbBand Q e o m b e b (BFsKeep Q o (BFsInside Q e o z) G) := by
  refine bzb_finite (R:=fun p b => ∀ a y z, CountLength Q e o a j →
    am_mul Q e o p a y → am_mul Q e o t y z →
      BZbBand Q e o m b e b (BFsKeep Q o (BFsInside Q e o z) G)) w hN ?_
  intro p hp
  obtain ⟨s,hs,tp⟩ := cd_mul w ht hp.1
  obtain ⟨l,hl,all⟩ := prior s m hs (aq_live w tp nt hp.2.1) hm nm
  refine ⟨l,hl,?_⟩
  intro q b _ pq lb a y z len qa ty
  have sa := am_compose w tp (am_move w qa (am_rev pq) am_refl am_refl) ty
  exact bzb_relax w lb lb (all a z len sa)

#print axioms bzb_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
