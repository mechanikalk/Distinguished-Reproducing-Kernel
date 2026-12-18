import RHExactGeometry
import RHExactReading
import RHSilenceRecovery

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


/-- Recover both reading laws with the very same f at every
    joint point. The exception is excluded by an actual nonloop. -/
theorem exact_supply (h : Q e e ∧ (∃ x y, ¬ Q x y) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v) :
    (∃ d t, Q d t ∧ ¬ Q d d) ∧
    ((∀ k x, Q k x ↔ EchoContact Q k x) ∧ Q e e ∧
    (∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) ∧
    (∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t) ∧
    (∀ a b u v, ContactPath Q e a e a → ContactPath Q e b e b →
      ContactPath Q e a b u → ContactPath Q e b a v → Contact.Row Q u v) ∧
    ∃ f, (∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)) ∧
    ∀ d, Q d e → Q d f →
    (∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b) ∧
    (∀ a b z u v, CrossReading Q e f d a b z → CrossReading Q e f d e a u →
      CrossReading Q e f d e z v → CrossReading Q e f d u b v)) := by
  obtain ⟨ee,miss,read,equalize,law⟩ := h
  obtain ⟨r,comm,⟨o,zero⟩,project,join,polar,two,no⟩ :=
    exact_geometry ee ⟨miss,read,equalize⟩
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨f,s,fs,perp⟩ := polar e e ee
  have fe := (perp e).1.mp (.inl am_refl)
  have quiet (x : X) := (perp x).2.mp
  have off := echo_off sym p ee fe (.inl am_refl) (.inl am_refl) ee fs
  have both := two e e f ee off
  obtain ⟨d,ed,fd⟩ := join e f off
  have de := sym _ _ ed
  have df := sym _ _ fd
  have probe := (corner_search sym p ee fe project).2
  refine ⟨⟨d,e,de,no e d f ee de df (fe f (.inl am_refl))⟩,
    r,ee,project,join,(diag_products r ee).mp comm,f,perp,?_⟩
  intro k ke kf
  have consistent := law f k (quiet f (.inl am_refl)) ke kf
  exact ⟨exact_unit zero fe quiet consistent,
    exact_assoc r both ke kf (silence_total sym p zero ee fe probe join ke kf) consistent⟩

/-- The two motions and the agreement required at the unit.
    The solution does not occur in this construction. -/
theorem exact_inputs (h : Q e e ∧ (∃ x y, ¬ Q x y) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v) :
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧
    ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) := by
  obtain ⟨⟨d,t,dt,miss⟩,common⟩ := exact_supply h
  obtain ⟨r,ee,tests⟩ := silence_supply common
  exact corner_inputs ⟨r,ee,fun all => miss (all d t dt),tests⟩

#print axioms exact_supply
#print axioms exact_inputs
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
