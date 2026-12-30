import RHReachTransport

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


/-- Resolving one direction decides the individual contact. -/
theorem reach_contact (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (k x : X) : Q x k ∨ ¬ Q x k := by
  rcases resolve k x with ⟨i,h,xi⟩|⟨o,z,p⟩
  · rcases h with row|off
    · exact .inl ((rw_column sym row).mp xi)
    exact .inr (fun xk => off ⟨x,sym _ _ xk,sym _ _ xi⟩)
  exact .inr (fun xk => z k ((p k (.inl am_refl)).mp xk))

theorem reach_stable (sym : ∀ x y, Q x y → Q y x)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (nn : ¬ ¬ Contact.Row Q x y) :
    Contact.Row Q x y := by
  have go {a b : X} (h : ¬ ¬ Contact.Row Q a b) (i : X) (ai : Q a i) : Q b i := by
    rcases reach_contact sym resolve i b with bi|miss
    · exact bi
    exact (h (fun row => miss ((row i).mp ai))).elim
  exact fun i => ⟨go nn i,go (fun no => nn (fun row => no (am_rev row))) i⟩

theorem reach_cases (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) : ∀ x, Origin Q x ∨ ∃ t, Q x t := by
  intro x
  rcases resolve x x with ⟨i,_,xi⟩|⟨o,z,h⟩
  · exact .inr ⟨i,xi⟩
  exact .inl (report_silent point z (fun i xi a => z i ((h i xi).mp a)))

theorem reach_read (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (ks : Q k s) (kt : Contact.A Q k t) (xt : Q x t) (yt : Q y t) :
    Contact.Agree Q k x y := by
  have same := (frame_directional sym).mpr (rb_shift_meet sym xt yt)
  exact fun i ki => same i ((flat _ _ _ _ ks (sym _ _ xt) kt i).mp ki)

/-- Reproduce a reading along any direction meeting its reference.
    This uses only the contact transfer between live rows. -/
theorem reach_project (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (ki : Q k i) (x : X) :
    ∃ a, Contact.A Q i a ∧ Contact.Agree Q k x a := by
  rcases resolve k x with ⟨t,kt,xt⟩|⟨o,z,h⟩
  · obtain ⟨a,ia,ta⟩ := reg _ _ _ _ ki (sym _ _ xt) kt
    exact ⟨a,ia,reach_read sym flat ki kt xt (sym _ _ ta)⟩
  exact ⟨o,.inr (fun ⟨j,_,oj⟩ => z j oj),h⟩

theorem reach_self (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v) (ks : Q k s) (x : X) :
    ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a := by
  obtain ⟨v,kv,hit⟩ := target _ _ ks
  obtain ⟨a,va,xa⟩ := reach_project sym flat reg resolve hit x
  exact ⟨a,(flat _ _ _ _ ks (sym _ _ hit) kv a).mpr va,xa⟩

theorem reach_quiet (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i) (et : Q e t)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) : ¬ Q a b := by
  intro ab
  obtain ⟨i,bi,ei⟩ := reg _ _ _ _ ab et (local_incidence ea)
  have fi := local_incidence ((flat _ _ _ _ (sym _ _ ab) (sym _ _ ei) bi f).mp
    (local_incidence fb))
  exact fe i fi ei

theorem reach_off (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v) (et : Q e t)
    (fe : ∀ b, Contact.A Q f b → ¬ Q e b)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b)
    (as' : Q a s) (bu : Q b u) : ¬ Contact.A Q a b := by
  intro ab
  obtain ⟨v,av,hit⟩ := target _ _ as'
  have af := (flat _ _ _ _ as' bu ab f).mpr (local_incidence fb)
  have fv := (flat _ _ _ _ as' (sym _ _ hit) av f).mp af
  exact reach_quiet sym flat reg et fe ea (local_incidence fv) hit

#print axioms reach_contact
#print axioms reach_stable
#print axioms reach_cases
#print axioms reach_read
#print axioms reach_project
#print axioms reach_self
#print axioms reach_quiet
#print axioms reach_off
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
