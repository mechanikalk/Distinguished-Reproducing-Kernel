import RHEchoStep
import RHEchoAgreement
import RHEchoTurn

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

/-- A point silent along the first direction belongs to the second.
    The calculation uses no turn. -/
theorem echo_silent (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (et : Q e t) (fs : Q f s) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (miss : ∀ i, Contact.A Q e i → ¬ Q x i) : Contact.A Q f x := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  obtain ⟨b,fb,xb⟩ := echo_self sym p zero fs (probe f x)
  have row := both x b (fun i ei => ⟨fun h => (miss i ei h).elim,
    fun h => (echo_quiet sym p et fe ei fb (sym _ _ h)).elim⟩) xb
  exact frame_direction.mpr (am_along (frame_direction.mp fb) (am_rev row))

/-- Only points giving a positive reading on the first direction
    remain to be checked. -/
theorem echo_turn_all (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (ee : Q e e) (fs : Q f s) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (both : ∀ i j, Contact.Agree Q e i j → Contact.Agree Q f i j → Contact.Row Q i j)
    (turn : ∀ x t, Contact.A Q e t → Q x t → ∃ v, PathTurn Q f e x v)
    (x : X) : ∃ v, PathTurn Q f e x v := by
  rcases probe e x with ⟨i,ei,xi⟩|miss
  · exact turn x i ei xi
  obtain ⟨u,_,xu⟩ := echo_turn r ee fe (echo_silent r zero ee fs fe probe both miss)
  exact ⟨u,xu⟩

/-- A test through e that misses the second direction is already
    the e test, so only tests seeing both directions remain. -/
theorem echo_forward (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (ee : Q e e) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (one : ∀ i j, Q i e → Q j e → Contact.Agree Q f i j → Contact.Row Q i j)
    (send : ∀ k x a u v t, Q k e → Contact.A Q f t → Q k t → Contact.A Q e a →
      Contact.Agree Q k x a → LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (ke : Q k e) (ea : Contact.A Q e a) (same : Contact.Agree Q k x a)
    (xu : LocalStep Q e f x u) (av : LocalStep Q e f a v) : Contact.Agree Q k u v := by
  rcases probe f k with ⟨i,fi,ki⟩|miss
  · exact send k x a u v i ke fi ki ea same xu av
  have row := one k e ke ee (fun i fi =>
    ⟨fun h => (miss i fi h).elim,fun h => (fe i fi h).elim⟩)
  have dirs := echo_line (echo_contact.mpr r).1 (echo_contact.mpr r).2 ee
    (show Contact.A Q e k from .inl row) ke
  have eq := (echo_agree r one xu av).1 (fun t et => same t ((dirs t).mp et))
  exact fun t kt => eq t ((dirs t).mpr kt)

#print axioms echo_silent
#print axioms echo_turn_all
#print axioms echo_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
