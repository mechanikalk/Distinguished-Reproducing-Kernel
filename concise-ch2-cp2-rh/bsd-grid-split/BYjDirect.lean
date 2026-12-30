import BYjRange
import BYjTogether
import BYjArea
import BCvPowers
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

/-- Both outputs and the growth bound follow from the recovered tables.
    No choice of a chain or a free point is needed. -/
def BYjCore (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ T n c s b, CountRead Q e o T n c s → IntrinsicSum Q n e b →
    BOScan Q e o (BFsKeep Q o T (BAOnes Q e)) o n c ∧
    ∃ u z, BOTotal Q e o (BFsKeep Q o T (BAOnes Q e)) n u ∧ am_mul Q e o b c z ∧
      IntrinsicSum Q u s z) ∧
  ∀ A B h, Whole Q e o A → Whole Q e o B → BUMask Q e o A B h → ¬ SameRow Q h o →
    ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
      (∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧ BGrLinear Q e o k G ∧ BYjRange Q e o k G) ∧
      BYjTogether Q e o G

theorem byj_core (w : rw_marked Q e o f M D P) : BYjCore Q e o := by
  refine ⟨fun _ _ _ _ _ => byj_area w,?_⟩
  intro A B h hA hB mask nh i G path
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  obtain ⟨k,hk,nk,lin⟩ := bcv_linear w hA hB mask nh path
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  obtain ⟨l,hl,_,next⟩ := bcv_linear w hA hB mask nh (bo_more path ij)
  exact ⟨⟨k,hk,nk,lin,byj_range w data hk lin⟩,byj_together w data hl next⟩

theorem byj_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L f, Origin Q o ∧ rax_solution Q e K L ∧
      (BYjCore Q e o) ∧
      hs_member K L (BYjCore Q e o) ∧
      ∃ M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := byj_core w
  exact ⟨o,_,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,w,kc,lc⟩

#print axioms BYjCore
#print axioms byj_core
#print axioms byj_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
