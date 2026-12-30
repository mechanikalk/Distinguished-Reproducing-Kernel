import RHAxisReadRecord


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

/-- The equation alone is equivalent to reconstruction of the
    table from its selected solutions, contact by contact. The
    converse only calls a solution when given an actual contact. -/
theorem axisread_contacts :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ↔
    ∀ k t, Q k t ↔ ∃ e, Q e e ∧
      rax_solution Q e (PathCompact Q e) (PathPartner Q e) ∧ Links (PathPartner Q e) k t := by
  constructor
  · intro h k t
    constructor
    · intro kt
      obtain ⟨e,K,L,ee,s⟩ := axisread_criterion.mpr ⟨⟨k,t,kt⟩,h⟩
      have sol := (incidence_equation s).1
      exact ⟨e,ee,sol,(unitrow_readback sol ee k t).mp kt⟩
    rintro ⟨_,ee,s,link⟩
    exact (unitrow_readback s ee k t).mpr link
  intro recov x k t
  constructor
  · intro kt
    obtain ⟨e,ee,s,_⟩ := (recov k t).mp kt
    exact ((axisread_criterion.mp ⟨e,_,_,ee,s⟩).2 x k t).mp kt
  intro answer
  have kept := answer
  obtain ⟨_,_,z,_,_,_,tz,_⟩ := answer
  obtain ⟨e,ee,s,_⟩ := (recov t z).mp tz
  exact ((axisread_criterion.mp ⟨e,_,_,ee,s⟩).2 x k t).mpr kept

/-- The null table really is fixed. No constructive decision
    between an empty and an inhabited table is assumed. -/
theorem axisread_empty (empty : ∀ x y, ¬ Q x y) :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) ∧
    ¬ ∃ e K L, Q e e ∧ rax_solution Q e K L :=
  ⟨axisread_contacts.mpr (fun k t =>
    ⟨fun kt => (empty k t kt).elim,fun ⟨e,ee,_⟩ => (empty e e ee).elim⟩),
    fun ⟨e,_,_,ee,_⟩ => empty e e ee⟩

/-- A positive entry and a self-contact give equivalent ways of
    excluding the null table once the equation holds. -/
theorem axisread_nonempty (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    (∃ x y, Q x y) ↔ (∃ e, Q e e) :=
  ⟨fun a => (axisread_inputs ⟨a,h⟩).1,fun ⟨e,ee⟩ => ⟨e,e,ee⟩⟩

#print axioms axisread_contacts
#print axioms axisread_empty
#print axioms axisread_nonempty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
