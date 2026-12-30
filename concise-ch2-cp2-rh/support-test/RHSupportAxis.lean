import RHSupportDiagonal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live


/-- A live nonunit on one direction separates the units on that
    direction from all other directions. No row decision is needed. -/
theorem support_parallel (ee : Q e e) (ff : Q f f)
    (back : ∀ t, Contact.A Q f t → ¬ Q e t)
    (ea : Contact.A Q e a) (ai : Q a i) (small : ¬ Q a a)
    (gg : Q g g) (quiet : ∀ t, Contact.A Q f t → ¬ Q g t) :
    Contact.A Q e g := by
  have silent := pencil_quiet bare live ee back ea
  have ag : Contact.A Q a g := by
    right
    rintro ⟨t,at',gt⟩
    have row := bare_silent_meet bare ff silent quiet at' gt
    exact small ((row a).mpr (bare_symmetric bare _ _ ((row g).mpr gg)))
  obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) ee ea ai
  exact local_incidence ((p.1.2.2 m g).mpr (local_incidence ag))

/-- A nonblank row silent in the transverse direction has the
    same unit axis as any unit covering it, even without a hit. -/
theorem support_along (ee : Q e e) (ff : Q f f)
    (back : ∀ t, Contact.A Q f t → ¬ Q e t)
    (ea : Contact.A Q e a) (ai : Q a i) (small : ¬ Q a a)
    (gg : Q g g) (gx : Contact.A Q g x)
    (quiet : ∀ t, Contact.A Q f t → ¬ Q x t) (nz : ¬ Origin Q x) :
    Contact.A Q e x := by
  have sym := bare_symmetric bare
  have silent : ∀ t, Contact.A Q f t → ¬ Q g t := by
    intro t ft gt
    apply nz
    intro j xj
    obtain ⟨_,_,p,m⟩ := overlap_reach live sym gg gx xj
    obtain ⟨b,tb⟩ := p.2.1.1 t
    exact quiet b ((p.2.1.2.2 tb f).mp ft) ((p.2.2 m tb).mp gt)
  have eg := support_parallel bare live ee ff back ea ai small gg silent
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym ee eg gg
  exact local_incidence ((p.1.2.2 m x).mpr (local_incidence gx))

/-- A difference of two distinct axial points stays on the axis.
    Only the subtrahend and the auxiliary nonunit need contacts. -/
theorem support_axis_sub (zero : Origin Q o) (ee : Q e e)
    (ea : Contact.A Q e a) (ai : Q a i) (small : ¬ Q a a)
    (ex : Contact.A Q e x) (ey : Contact.A Q e y) (yt : Q y t)
    (l : ActiveLink Q x y d o) (ne : ¬ Contact.Row Q x y) :
    Contact.A Q e d := by
  obtain ⟨f,ff,_,back⟩ := overlap_perpendicular bare live ee
  have agree : Contact.Agree Q f x y := fun b fb =>
    ⟨fun h => (pencil_quiet bare live ee back ex b fb h).elim,
     fun h => (pencil_quiet bare live ee back ey b fb h).elim⟩
  obtain ⟨g,gg,gd⟩ := affine_cover_difference bare zero yt l
  exact support_along bare live ee ff back ea ai small gg gd
    ((stable_difference bare live f zero l).mp (fun no => no agree))
    (fun z => ne ((projection_zero bare zero l).mp z))

/-- Equality of axial points is decidable when one of them has a contact. -/
theorem support_compare (ee : Q e e) (ex : Contact.A Q e x)
    (ey : Contact.A Q e y) (yt : Q y t) :
    Contact.Row Q x y ∨ ¬ Contact.Row Q x y := by
  obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) ee ey yt
  rcases local_incidence ((p.1.2.2 m x).mp (local_incidence ex)) with row|apart
  · exact .inl row
  exact .inr (fun h => apart ⟨t,yt,(h t).mpr yt⟩)

/-- To decide whether x is blank, first compare x to the unit.
    In the unequal case compare x−e and −e, which lie on the same
    axis. The construction does not search the row of x. -/
theorem support_zero (zero : Origin Q o) (ee : Q e e)
    (ea : Contact.A Q e a) (ai : Q a i) (small : ¬ Q a a)
    (ex : Contact.A Q e x) (ni : Q n j) (opp : ActiveLink Q o e n o) :
    Origin Q x ∨ ¬ Origin Q x := by
  rcases support_compare bare live ee ex (.inl am_refl) ee with same|ne
  · exact .inr (fun blank => blank e ((same e).mpr ee))
  obtain ⟨d,l⟩ := projection_difference bare zero ee x
  have ed := support_axis_sub bare live zero ee ea ai small ex (.inl am_refl) ee l ne
  have en := support_axis_sub bare live zero ee ea ai small (polar_zero_axis zero e)
    (.inl am_refl) ee opp (fun same => zero e ((same e).mpr ee))
  have eq := projection_cancel bare zero zero ee l opp
  rcases support_compare bare live ee ed en ni with dn|apart
  · exact .inl (fun t xt => zero t ((eq.mpr dn t).mp xt))
  exact .inr (fun blank => apart (eq.mp (fun t =>
    ⟨fun xt => (blank t xt).elim,fun ot => (zero t ot).elim⟩)))

#print axioms support_parallel
#print axioms support_along
#print axioms support_axis_sub
#print axioms support_compare
#print axioms support_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
