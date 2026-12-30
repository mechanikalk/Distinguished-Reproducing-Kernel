import BYpGrowth
import BCeWide
import RHPolarSelection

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

/-- Choose the prime before the layer. Every retained prime beyond two
    works, and one bound then covers all scales for that layer. -/
def BYpCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∃ t, IntrinsicSum Q e e t ∧
      (∃ p, CountPrime Q e o p ∧ ¬ CountDvd Q e o p h ∧ Smaller Q e o t p) ∧
      ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p h → Smaller Q e o t p →
        ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
          ∃ r, rc_count Q e o r ∧ BYpGrowth Q e o p G r

theorem byp_core (w : rw_marked Q e o f M D P) : BYpCore Q e o := by
  intro A B h hA hB mask nh
  have hh := ((bu_mask w hA hB).2 h mask).1
  obtain ⟨t,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨p,_,hp,_,keep,tp⟩ := bv_witness w
    (bv_join w (bv_keep hh nh) (bce_after w (rc_succ (count_one w) two)))
  exact ⟨t,two,⟨p,hp,keep,tp⟩,fun _ prime good large _ _ =>
    byp_all w hA hB hh prime good two large⟩

theorem byp_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L f, Origin Q o ∧ rax_solution Q e K L ∧
      (BYpCore Q e o) ∧
      hs_member K L (BYpCore Q e o) ∧
      ∃ M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := byp_core w
  exact ⟨o,_,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,w,kc,lc⟩

#print axioms BYpCore
#print axioms byp_core
#print axioms byp_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
