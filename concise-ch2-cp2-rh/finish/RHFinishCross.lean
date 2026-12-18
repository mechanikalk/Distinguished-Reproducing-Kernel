import RHFinishSilent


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



/-- A common reading of two live axis points must be positive.
    Otherwise its reference would be invisible to both axes. -/
theorem finish_joint (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (ee : Q e e) (fs : Q f s)
    (visible : ∀ x t, Q x t → (∀ b, Contact.A Q f b → ¬ Q x b) →
      (∀ b, Contact.A Q e b → ¬ Q x b) → False)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) (ai : Q a i) (bj : Q b j) :
    ∃ l, Q a l ∧ Q b l := by
  obtain ⟨k,t,kt,same⟩ := eq a b
  rcases resolve k a with ⟨l,kl,al⟩|⟨o,z,h⟩
  · exact ⟨l,al,(same l kl).mp al⟩
  have ak (u : X) (ku : Contact.A Q k u) (au : Q a u) := z u ((h u ku).mp au)
  have bk (u : X) (ku : Contact.A Q k u) (bu : Q b u) := ak u ku ((same u ku).mpr bu)
  exact (visible k t kt
    (fun u fu ku => reach_quiet sym flat reg bj bk ((flat _ _ _ _ fs bj fb u).mp fu)
      (.inl am_refl) (sym _ _ ku))
    (fun u eu ku => reach_quiet sym flat reg ai ak ((flat _ _ _ _ ee ai ea u).mp eu)
      (.inl am_refl) (sym _ _ ku))).elim

/-- Realize two specified readings without assuming the existence
    of a step. Blank inputs are handled on their own axes. -/
theorem finish_cross (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (cases : ∀ x, Origin Q x ∨ ∃ t, Q x t) (eq : ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y)
    (quiet : ∀ b, Contact.A Q e b → ¬ Q f b) (ee : Q e e) (fs : Q f s)
    (visible : ∀ x t, Q x t → (∀ b, Contact.A Q f b → ¬ Q x b) →
      (∀ b, Contact.A Q e b → ¬ Q x b) → False)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) :
    ∃ x, Contact.Agree Q e x a ∧ Contact.Agree Q f x b := by
  rcases cases a with za|⟨i,ai⟩
  · exact ⟨b,fun u eu => ⟨fun bu => (reach_quiet sym flat reg fs quiet fb eu bu).elim,
      fun au => (za u au).elim⟩,fun _ _ => Iff.rfl⟩
  rcases cases b with zb|⟨j,bj⟩
  · exact ⟨a,fun _ _ => Iff.rfl,fun u fu =>
      ⟨fun au => (reach_quiet sym flat reg fs quiet fu ea (sym _ _ au)).elim,
       fun bu => (zb u bu).elim⟩⟩
  obtain ⟨u,au,hit⟩ := target a i ai
  obtain ⟨v,bv,seen⟩ := target b j bj
  have eu := (flat _ _ _ _ ee ai ea u).mpr au
  have fv := (flat _ _ _ _ fs bj fb v).mpr bv
  obtain ⟨x,ux,vx⟩ := finish_joint sym flat reg resolve eq ee fs visible eu fv
    (sym _ _ hit) (sym _ _ seen)
  exact ⟨x,reach_read sym flat ee eu (sym _ _ ux) hit,
    reach_read sym flat fs fv (sym _ _ vx) seen⟩

#print axioms finish_joint
#print axioms finish_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
