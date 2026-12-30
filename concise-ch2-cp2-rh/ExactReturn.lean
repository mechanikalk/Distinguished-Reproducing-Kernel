import RHPolarSelection

set_option autoImplicit false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

/-- The return equations characterize existence and uniqueness at every
    unit. One constructed pair records the equations, this characterization
    for all relations, and the rule used to record them. -/
theorem exact_return :
    let datum (X : Type) (Q : X → X → Prop) :=
      (∃ x y, Q x y) ∧
      (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
        ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
      (∀ e x, Q e e → Contact.A Q e x → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
        ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
          (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))
    let law := ∀ (X : Type) (Q : X → X → Prop), datum X Q ↔
      (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ K L, rax_solution Q e K L ∧
        ∀ A B, rax_solution Q e A B ↔
          (∀ x y z, A x y z ↔ K x y z) ∧ (∀ x y z, B x y z ↔ L x y z)
    law ∧ ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      Q e e ∧ rax_solution Q e K L ∧
      hs_member K L (datum X Q ∧ law ∧ ∀ P, P ↔ hs_member K L P) := by
  intro datum law
  have proved : law := by
    intro X Q
    constructor
    · intro given
      obtain ⟨unit,select⟩ := polar_select given
      refine ⟨unit,fun e ee => ?_⟩
      obtain ⟨pair,unique,_⟩ := select e ee
      exact ⟨_,_,pair,unique⟩
    rintro ⟨⟨e,ee⟩,all⟩
    obtain ⟨K,L,pair,_⟩ := all e ee
    exact polar_recover pair ee
  obtain ⟨X,Q,e,K,L,ee,pair,record⟩ := polar_closed
  obtain ⟨input,_,_,rule⟩ := hs_member_read record
  exact ⟨proved,X,Q,e,K,L,ee,pair,(rule _).mp ⟨input,proved,rule⟩⟩

#print axioms exact_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
