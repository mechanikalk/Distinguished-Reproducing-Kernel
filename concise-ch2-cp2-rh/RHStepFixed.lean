import RHStepReturn
import RHStepPoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- For fixed geometric tests the entire remaining condition is
    exact return of the point relation. The geometric tests
    themselves already supply a blank. -/
theorem step_frontier (geo : (∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) :
    (∃ K L, rax_solution Q e K L) ↔ (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) := by
  have prior := step_equivalence.mpr geo
  obtain ⟨sym,loop,roots,f,_,rows,_,flow⟩ := geo
  obtain ⟨_,o,zero⟩ := step_start sym loop roots (step_total rows) ((blank_flow sym).mpr flow)
  refine ⟨fun sol => (step_fixed zero).mpr
    (self_point (contact_direction_iff.mpr ⟨loop,sol⟩)),?_⟩
  intro fixed
  have point := (step_fixed zero).mp fixed
  exact (blank_column.mpr ⟨prior,o,zero,
    fun k _ => (blank_switch zero).mp point k⟩).2

theorem step_fixed_criterion :
    (Q e e ∧ ∃ K L, rax_solution Q e K L) ↔
    ((∀ x y, Q x y → Q y x) ∧ Q e e ∧
    (∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a) ∧
    ∃ f, Q f f ∧
    (∀ x y, Contact.Row Q x y ↔
      ∃ u, LocalStep Q e f x u ∧ LocalStep Q e f y u) ∧
    (∀ k x a u v, Q k e → sx_quiet Q f a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    ∀ x, (∃ u, TestAt Q f e x u) ∧ ∀ u, TestAt Q f e x u → Origin Q u → Origin Q x) ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) := by
  constructor
  · intro sol
    have geo := step_equivalence.mp (blank_column.mp sol).1
    exact ⟨geo,(step_frontier geo).mp sol.2⟩
  rintro ⟨geo,fixed⟩
  exact ⟨geo.2.1,(step_frontier geo).mpr fixed⟩

#print axioms step_frontier
#print axioms step_fixed_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
