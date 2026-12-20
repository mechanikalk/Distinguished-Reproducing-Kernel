import RHPolarSelection
import ThermalLabelReadback
import ThermalDirectionReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Selection with no blank in the input. The diagonal of the
    partner identifies exactly the points common to all directions.
    The selected tables are unique, including all their output names. -/
theorem thermal_direction_select (given :
    (∃ p t, Q p t ∧ ¬ (∀ i, Contact.A Q i t)) ∧ DirectionalEntryReturn Q ∧
    (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ K L, rax_solution Q e K L ∧
      (∀ K' L', rax_solution Q e K' L' ↔
        (∀ x y a, K' x y a ↔ K x y a) ∧ (∀ x y b, L' x y b ↔ L x y b)) ∧
      (∀ b, L e e b ↔ ∀ k, Contact.A Q k b) ∧
      (∀ x y b, L x y b → (Q x y ↔ L e e b)) := by
  have start := thermal_direction_iff.mpr ⟨given.1,given.2.1⟩
  obtain ⟨unit,all⟩ := polar_select ⟨start.1,start.2,given.2.2⟩
  refine ⟨unit,?_⟩
  intro e ee
  obtain ⟨sol,unique,_⟩ := all e ee
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have ret := thermal_shared_at start.2 (ra_origin w)
  have read := thermal_label_readback w ee k' l' ret
  exact ⟨_,_,sol,unique,read.1,read.2.1⟩

#print axioms thermal_direction_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
