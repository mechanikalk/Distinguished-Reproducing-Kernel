import RHEchoCross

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

/-- These two questions concern a single line and a single pair.
    No turn, agreement preservation, diagonal or field is assumed. -/
theorem echo_step (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (et : Q e t) (fs : Q f s) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (probe : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨ ∀ t, Contact.A Q k t → ¬ Q x t)
    (join : ∀ a b, ¬ Contact.A Q a b → ∃ t, Q a t ∧ Q b t)
    (x : X) : ∃ u, LocalStep Q e f x u := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  exact echo_diagram sym p zero et fs fe (fun k y go => go (probe k y))
    (fun a b off go => go (join a b off)) x (fun u => u)

/-- Without answers to either search question, every individual
    refutation still gives a contradiction constructively. -/
theorem echo_possible (r : ∀ k x, Q k x ↔ EchoContact Q k x)
    (zero : Origin Q o) (et : Q e t) (fs : Q f s) (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (x : X) : ¬ ¬ ∃ u, LocalStep Q e f x u := by
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  intro none
  refine echo_diagram sym p zero et fs fe ?_ ?_ x none
  · intro k y go
    exact go (.inr (fun t kt yt => go (.inl ⟨t,kt,yt⟩)))
  intro a b off go
  exact off (.inr go)

#print axioms echo_step
#print axioms echo_possible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
