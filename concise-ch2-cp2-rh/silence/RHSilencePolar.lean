import RHSilenceExact
import RHSilenceLaws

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

/-- One direction is given as the silent set of e. The reverse
    direction follows from exact return, association, and separation. -/
theorem silence_polar (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (orth : ∀ x, Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t)
    (df : Q d f)
    (same : ∀ k a b, Q k e → (∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) →
      (CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b))
    (assoc : ∀ a b c u v, CrossReading Q e f d a b c → CrossReading Q e f d e a u →
      CrossReading Q e f d e c v → CrossReading Q e f d u b v) :
    ∀ x, (Contact.A Q e x ↔ ∀ t, Contact.A Q f t → ¬ Q x t) ∧
      (Contact.A Q f x ↔ ∀ t, Contact.A Q e t → ¬ Q x t) := by
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  have fe (b : X) (fb : Contact.A Q f b) (eb : Q e b) :=
    (orth b).mp fb e (.inl am_refl) (sym _ _ eb)
  have both := silence_separate r zero ee probe orth df (silence_forward same)
    (silence_determined sym norm zero ee fe same assoc)
  exact silence_perp r zero ee (sym _ _ df) fe probe both

/-- Conversely, on the represented second inputs, the original
    transfer is an equivalence. This also covers k=e, where only
    blank second readings are possible. -/
theorem silence_exact (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o)
    (ee : Q e e)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (de : Q d e) (df : Q d f)
    (unit : ∀ k a b, Q k e → CrossReading Q e f k e a b → CrossReading Q e f d e a b)
    (k a b : X) (ke : Q k e) (rep : ∃ t, Contact.A Q f t ∧ Contact.Agree Q k t a) :
    CrossReading Q e f k e a b ↔ CrossReading Q e f d e a b := by
  refine ⟨unit k a b ke,?_⟩
  intro h
  obtain ⟨sym,norm⟩ := echo_contact.mpr r
  obtain ⟨t,ft,ta⟩ := rep
  have cross : ∃ x, Contact.Agree Q e e x ∧ Contact.Agree Q f t x :=
    echo_cross sym norm zero ee (sym _ _ df) fe (fun l i go => go (probe l i))
      (fun i j off go => go (join i j off)) e t (fun g => g)
  obtain ⟨x,ex,tx⟩ := cross
  obtain ⟨v,ev,xv⟩ := echo_project sym norm zero ke (probe k x)
  have g : CrossReading Q e f k e a v :=
    ⟨h.1,h.2.1,ev,t,x,ft,ta,fun i ei => (ex i ei).symm,fun i fi => (tx i fi).symm,xv⟩
  exact corner_name g am_refl am_refl (diag_unique r both de df (unit k a v ke g) h)

#print axioms silence_polar
#print axioms silence_exact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
