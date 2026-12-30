import RHEchoOff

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

/-- Sufficiency before selecting the geometry. No global existence
    of steps or turns is used. The tests on mixed readings remain. -/
theorem echo_inputs (h : (∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    ∃ f o, Q f f ∧ (∀ t, ¬ Q o t) ∧ (∀ b, Contact.A Q f b → ¬ Q e b) ∧
    (∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j) ∧
    (∀ x t, Contact.A Q e t → Q x t → ∃ v, PathTurn Q f e x v) ∧
    (∀ k x a u v t, Q k e → Contact.A Q f t → Q k t → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨r,ee,probe,join,f,o,ff,z,fe,both,turn,send⟩ := h
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have one := fun i j (ie : Q i e) (je : Q j e) =>
    both i j ((frame_directional sym).mpr (rb_shift_meet sym ie je))
  refine ⟨sym,ee,p,f,ff,?_,fun _ _ _ _ _ => echo_forward r ee fe probe one send⟩
  intro x
  obtain ⟨u,xu⟩ := echo_step r z ee ff fe probe join x
  obtain ⟨v,xv⟩ := echo_turn_all r z ee ff fe probe both turn x
  exact ⟨u,v,xu,xv⟩

#print axioms echo_inputs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
