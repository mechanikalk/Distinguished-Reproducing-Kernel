import BXqJoint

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

/-- Exact local tests, followed by a constructive alternative
    for the same equation, valid without a bound or a chain. -/
def BXqCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h → BXqGrid Q e o A B h p) ∧
    ∀ E, rc_count Q e o E →
      BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧ BXqGrid Q e o A B h p ∧
        BXqLink Q e o (BUCoeff Q e o A B h) E p) ∧
      ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
        (∀ k a, rc_count Q e o k → rc_count Q e o a →
          BXqWitness Q e o A B h E t ∨ BXqSpike Q e o (BUCoeff Q e o A B h) k a) ∧
        ∀ k, rc_count Q e o k → BEAfter Q e o (BUCoeff Q e o A B h) e k →
          BXqWitness Q e o A B h E t

theorem bxq_core (w : rw_marked Q e o f M D P) : BXqCore Q e o := by
  intro A B h hA hB mask nh
  exact ⟨fun _ => bxq_grid w hA hB mask,fun _ hE =>
    ⟨bxq_link w hA hB mask nh hE,fun _ ht nt =>
      ⟨fun _ _ => bxq_joint w hA hB mask nh hE ht nt,
       fun _ => bxq_bound w hA hB mask nh hE ht nt⟩⟩⟩

/-- The locked input. Record the result only after constructing it. -/
theorem bxq_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      (BXqCore Q e o) ∧
      hs_member K L (BXqCore Q e o) ∧
      ∃ f M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := bxq_core w
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,_,w,kc,lc⟩

#print axioms BXqCore
#print axioms bxq_core
#print axioms bxq_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
