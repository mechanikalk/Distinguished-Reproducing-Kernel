import BYlTail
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

/-- Uniform in the row. The bound at a single precision requires
    no estimate at any other precision or on any earlier row. -/
def BYlCore (Q : X → X → Prop) (e o : X) : Prop :=
  (∀ n, rc_count Q e o n → ∃ r, BYlCut Q e o n r ∧ ∀ t, BYlCut Q e o n t → SameRow Q r t) ∧
  (∀ k, rc_count Q e o k →
    ∃ b, rc_count Q e o b ∧ ∀ n r x, rc_count Q e o n → Within Q e o b n →
      BYlCut Q e o n r → am_mul Q e o k r x → Within Q e o k r ∧ Within Q e o x n) ∧
  ∀ G, BOData Q e o G →
    (BOThin Q e o G ↔ BYlTail Q e o G) ∧
    (∀ n r, rc_count Q e o n → BYlCut Q e o n r →
      ∃ v, BYlValue Q e o G n r v ∧ ∀ y, BYlValue Q e o G n r y → SameRow Q v y) ∧
    (∀ n r v, rc_count Q e o n → BYlCut Q e o n r →
      (BYlValue Q e o (BODiv Q e o G) n r v ↔
        BOScan Q e o (BFsKeep Q o
          (fun d => ∀ p, CountPrime Q e o p → CountDvd Q e o p d → Within Q e o p r)
          (BKAt Q e o G n)) o n v)) ∧
    ∀ m p a j b, rc_count Q e o m → IntrinsicSum Q e e p → am_mul Q e o p p a →
      am_mul Q e o a m j → rc_count Q e o b →
      (∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → BYlAt Q e o G j n) →
      BEAfter Q e o G m e

theorem byl_core (w : rw_marked Q e o f M D P) : BYlCore Q e o := by
  refine ⟨?_,fun _ => byl_range w,?_⟩
  · intro n hn
    obtain ⟨r,cut⟩ := byl_choose w hn
    exact ⟨r,cut,fun _ => byl_unique w hn cut⟩
  intro G data
  exact ⟨byl_tail w data,fun _ _ => byl_value w data,fun _ _ _ => byl_inside w data,
    fun _ _ _ _ _ => byl_limit w data⟩

theorem byl_direct (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ o K L f, Origin Q o ∧ rax_solution Q e K L ∧
      (BYlCore Q e o) ∧
      hs_member K L (BYlCore Q e o) ∧
      ∃ M D P, rw_marked Q e o f M D P ∧
        (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, L x y z ↔ ac_partner Q e o x y z) := by
  obtain ⟨unit,all⟩ := polar_select given
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,kc,lc⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have proof := byl_core w
  exact ⟨o,_,_,_,ra_origin w,sol,proof,(hs_member_rule sol _).mp proof,_,_,_,w,kc,lc⟩

#print axioms BYlCore
#print axioms byl_core
#print axioms byl_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
