import RHExactIncidence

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


/-- Before choosing any unit or using a reading composition law,
    the two unmarked consistency checks on a nonconstant relation
    supply the perpendicular and incidence results at every live row. -/
theorem exact_geometry (ij : Q i j) (h : (∃ x y, ¬ Q x y) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l)) :
    (∀ k x, Q k x ↔ EchoContact Q k x) ∧ hs_pair_order Q ∧ (∃ o, Origin Q o) ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ e t, Q e t → ∃ f s, Q f s ∧ ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    (∀ e t f, Q e t → ¬ Contact.A Q e f →
      ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    (∀ e d f, Q e e → Q d e → Q d f → ¬ Q e f → ¬ Q d d) := by
  obtain ⟨⟨x,y,miss⟩,read,equalize⟩ := h
  obtain ⟨r,comm,project⟩ := (exact_cells ij).mp read
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨o,zero⟩ := exact_blank sym p ij project equalize miss
  exact ⟨r,comm,⟨o,zero⟩,project,exact_join sym p equalize zero project,
    fun _ _ et => exact_polar sym p equalize zero et,
    fun _ _ _ et off _ _ ex fy => exact_two sym p equalize et off ex fy,
    fun _ _ _ => exact_exception sym p equalize⟩

#print axioms exact_geometry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
