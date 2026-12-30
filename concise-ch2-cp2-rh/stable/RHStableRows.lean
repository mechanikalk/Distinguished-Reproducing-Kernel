import RHPencilSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}


variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
include bare

/-- A positive column supplies a difference ending at a blank. The
    difference is blank by double negation, hence the rows coincide. -/
theorem stable_row (h : ¬ ¬ Contact.Row Q x y) : Contact.Row Q x y := by
  have go {a b : X} (nn : ¬ ¬ Contact.Row Q a b) (t : X) (bt : Q b t) : Q a t := by
    obtain ⟨o,d,_,zero,link,_⟩ := (bare a b t).mp bt
    have vanishes := projection_zero bare zero link
    have blank : Origin Q d := fun i di => nn (fun ab => vanishes.mpr ab i di)
    exact (vanishes.mp blank t).mpr bt
  exact fun t => ⟨go (fun no => h (fun xy => no (fun i => (xy i).symm))) t, go h t⟩

/-- A common displacement between two pairs with live second
    points is likewise stable, via equality of their differences. -/
theorem stable_link (yt : Q y t) (vi : Q v i) (h : ¬ ¬ ActiveLink Q x y u v) :
    ActiveLink Q x y u v := by
  obtain ⟨_,_,_,zero,left,_⟩ := (bare x y t).mp yt
  obtain ⟨_,_,_,blank,right,_⟩ := (bare u v i).mp vi
  have cmp := projection_compare bare zero blank yt left right
  exact cmp.mpr (stable_row bare (fun no => h (fun link => no (cmp.mp link))))

variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include live

/-- A transverse pair separates all rows. Even double negations
    of the two readings suffice. -/
theorem stable_separation (ee : Q e e) (fi : Q f i)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a) (jj : Q j j)
    (active : ¬ (∀ a, Contact.A Q e a → ¬ Q j a)) :
    Contact.Row Q x y ↔ (¬ ¬ Contact.Agree Q f x y) ∧ (¬ ¬ Contact.Agree Q j x y) := by
  refine ⟨fun h => ⟨fun no => no (fun t _ => h t),fun no => no (fun t _ => h t)⟩,?_⟩
  rintro ⟨nf,nj⟩
  exact stable_row bare (fun no => nf (fun hf => nj (fun hj =>
    pencil_not_distinct bare live ee fi off jj active hf hj no)))

/-- Testing against a refutation permits any direction, including
    one for which neither a contact nor blankness has been given. -/
theorem stable_transport (k : X) (link : ActiveLink Q x y u v) :
    (¬ ¬ Contact.Agree Q k x y) ↔ (¬ ¬ Contact.Agree Q k u v) := by
  have go {a b c d : X} (edge : ActiveLink Q a b c d)
      (pos : ¬ ¬ Contact.Agree Q k a b) (no : ¬ Contact.Agree Q k c d) : False := by
    apply pos
    intro ab
    have blank : Origin Q k := by
      intro t kt
      obtain ⟨j,jj,dir⟩ := pencil_cover bare live kt
      exact pencil_weak bare live jj edge (fun z jz => ab z ((dir z).mp jz))
        (fun cd => no (fun z kz => cd z ((dir z).mpr kz)))
    have row : Contact.Row Q a b := fun t => ab t (.inr (fun ⟨z,kz,_⟩ => blank z kz))
    exact no (fun t _ => (projection_diagonal bare edge).mp row t)
  exact ⟨go link,go (active_rev link)⟩

/-- A reading of a difference against a blank is entirely negative. -/
theorem stable_difference (k : X) (zero : Origin Q o) (link : ActiveLink Q x y d o) :
    (¬ ¬ Contact.Agree Q k x y) ↔ ∀ t, Contact.A Q k t → ¬ Q d t := by
  apply (stable_transport bare live k link).trans
  exact ⟨fun nn t kt dt => nn (fun h => zero t ((h t kt).mp dt)),
    fun quiet no => no (fun t kt => ⟨fun dt => (quiet t kt dt).elim,fun ot => (zero t ot).elim⟩)⟩

#print axioms stable_row
#print axioms stable_link
#print axioms stable_separation
#print axioms stable_transport
#print axioms stable_difference
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
