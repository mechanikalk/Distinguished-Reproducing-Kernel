import BYdAt
import BYdBoth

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

/-- At the actual depth, test every chain length and every scan
    beyond one common exclusion. -/
def BYdCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
      ∃ s, rc_count Q e o s ∧ ¬ SameRow Q s o ∧
        (∀ j, (∃ C, BZkChain Q e o (BYdSpan Q e o A B i G s) j C) ↔ BUIndependent Q e o A B j) ∧
        (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYdAll Q e o A B i G s) ∧
        ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p s →
          ¬ CountDvd Q e o p t ∧ ¬ CountDvd Q e o p h ∧ BYdAt Q e o A B h i G p ∧
          ∀ F c r, BARead Q e o A B p F c r →
            (BOFades Q e o (BUCoeff Q e o A B h) i ↔ BYdSmall Q e o A B p i F G)

theorem byd_core (w : rw_marked Q e o f M D P) : BYdCore Q e o := by
  intro A B h hA hB mask nh i G path t ht nt
  obtain ⟨s,hs,ns,eq,good⟩ := byd_both w hA hB mask nh path ht nt
  refine ⟨s,hs,ns,fun _ => byd_rank w hA hB mask nh path hs ns,eq,?_⟩
  intro p hp ps
  obtain ⟨pt,ph,fixed⟩ := good p hp ps
  exact ⟨pt,ph,byd_at w hA hB mask nh path hp,fixed⟩

/-- The locked input. Record the result only after constructing it. -/
theorem byd_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L, Origin Q o ∧ rax_solution Q e K L ∧
      (BYdCore Q e o) ∧
      hs_member K L (BYdCore Q e o) ∧
      ∃ f M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := byd_core w
  exact ⟨o,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,_,w,kc,lc⟩

#print axioms BYdCore
#print axioms byd_core
#print axioms byd_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
