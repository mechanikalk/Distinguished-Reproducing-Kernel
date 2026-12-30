import BDrChain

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

/-- Equation recovery precedes any choice of depth. -/
def BDrCore (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ A B E J x u v a b c d, BDrLines Q e o A B x u v a b c d →
    BDrLines Q e o E J x u v a b c d → SameRow Q A E ∧ SameRow Q B J) ∧
  ∀ A B, Whole Q e o A → Whole Q e o B →
    (∀ C y, BUClosed Q e o A B C → BULive Q e o A B y → BUFree Q e o A B C y →
      ∃ k, BUSpan Q e o A B C y k ∧ BUFree Q e o A B C k ∧ ¬ BUSpan Q e o A B C k y ∧
        BDrBetween Q e o A B (BUSpan Q e o A B C k) (BUSpan Q e o A B C y)) ∧
    (∀ i C, BUChain Q e o A B i C → ¬ SameRow Q i o →
      ∃ H T, BUClosed Q e o A B H ∧ BUClosed Q e o A B T ∧
        (∀ z, T z → H z) ∧ (∀ z, H z → C z) ∧
        BDrBetween Q e o A B H C ∧ BDrBetween Q e o A B T H) ∧
    ∀ h, BUMask Q e o A B h →
      (∀ x u v a b c d, BDrLines Q e o A B x u v a b c d →
        ∀ E J,
          BDrLines Q e o E J x u v a b c d →
          Whole Q e o E ∧ Whole Q e o J ∧ (∃ g, BUMask Q e o E J g) ∧
          ∀ g, BUMask Q e o E J g → BDrRead Q e o A B h E J g) ∧
      ∀ C H, BDrBetween Q e o A B C H →
        ∀ E J,
          (∀ x u a, H x ∧ ¬ C x → H u ∧ ¬ C u → H a ∧ ¬ C a →
            BULine Q e o A B x u a → BULine Q e o E J x u a) →
          Whole Q e o E ∧ Whole Q e o J ∧ (∃ g, BUMask Q e o E J g) ∧
          ∀ g, BUMask Q e o E J g → BDrRead Q e o A B h E J g

theorem bdr_result (w : rw_marked Q e o f M D P) :
    BDrCore Q e o := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ => bdr_rigid w,?_⟩
  intro A B hA hB
  refine ⟨fun _ _ => bdr_free w hA hB,fun _ _ => bdr_chain w hA hB,?_⟩
  intro h mask
  exact ⟨fun _ _ _ _ _ _ _ lines _ _ => bdr_read w hA hB mask lines,
    fun _ _ part _ _ => bdr_inside w hA hB mask part⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bdr_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      BDrCore Q e o ∧ hs_member K L (BDrCore Q e o) ∧
      ∃ f M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bdr_result w
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,_,w,kc,lc⟩

#print axioms BDrCore
#print axioms bdr_result
#print axioms bdr_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
