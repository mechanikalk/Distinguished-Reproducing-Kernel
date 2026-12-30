import BYnForce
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

/-- The exclusion and loss come from the same masked equation, before
    the depth is chosen. Enlarging the exclusion is allowed only while
    preserving the original coefficient bound. -/
def BYnCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∃ d s t, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ IntrinsicSum Q d e s ∧
      rc_count Q e o t ∧ ¬ SameRow Q t o ∧ BRcGap Q e o A B h d s t ∧
      ∀ r, BRcGap Q e o A B h d s r → ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
        BYnForce Q e o (BUCoeff Q e o A B h) G i r s

theorem byn_core (w : rw_marked Q e o f M D P) : BYnCore Q e o := by
  intro A B h hA hB mask nh
  obtain ⟨d,s,t,hd,nd,ds,ht,nt,gap⟩ := brc_gap w hA hB mask nh
  have hh := ((bu_mask w hA hB).2 h mask).1
  exact ⟨d,s,t,hd,nd,ds,ht,nt,gap,fun _ more _ _ path => byn_force w hA hB hh hd nd ds more path⟩

theorem byn_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L f, Origin Q o ∧ rax_solution Q e K L ∧
      (BYnCore Q e o) ∧
      hs_member K L (BYnCore Q e o) ∧
      ∃ M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := byn_core w
  exact ⟨o,_,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,w,kc,lc⟩

#print axioms BYnCore
#print axioms byn_core
#print axioms byn_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
