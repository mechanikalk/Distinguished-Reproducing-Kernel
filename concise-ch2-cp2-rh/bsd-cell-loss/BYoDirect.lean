import BYoSlope
import BWnTransfer
import BWnShift
import BWnFlat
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

/-- An eventual quadratic bound at any one depth fixes the first-sum
    estimate and all root-length changes at every depth of this equation. -/
def BYoCore (Q : X → X → Prop) (e o : X) : Prop :=
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G k, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      rc_count Q e o k → BEAfter Q e o G e k →
      ∀ j H, BORepeat Q e o (BUCoeff Q e o A B h) j H →
        BWnSlope Q e o H ∧ BWnFlat Q e o H

theorem byo_core (w : rw_marked Q e o f M D P) : BYoCore Q e o := by
  intro A B h hA hB mask nh i G k path hk cap j H other
  have src := bu_data w (bu_law w hA hB (((bu_mask w hA hB).2 h mask).1))
  have data := (bo_layer w src path).2
  have out := (bo_layer w src other).2
  have chord := bwn_chord w data (bwn_shift w hA hB mask nh path)
  have base := (bwn_same w src path).mpr (byo_slope w data chord hk cap)
  have slope := (bwn_same w src other).mp base
  exact ⟨slope,bwn_flat w out (bwn_chord w out (bwn_shift w hA hB mask nh other)) slope⟩

theorem byo_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L f, Origin Q o ∧ rax_solution Q e K L ∧
      (BYoCore Q e o) ∧
      hs_member K L (BYoCore Q e o) ∧
      ∃ M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := byo_core w
  exact ⟨o,_,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,w,kc,lc⟩

#print axioms BYoCore
#print axioms byo_core
#print axioms byo_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
