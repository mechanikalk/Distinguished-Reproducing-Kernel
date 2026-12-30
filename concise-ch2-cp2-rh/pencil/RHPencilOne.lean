import RHPencilCommon
import RHPencilInterpolate
import RHPencilAgreement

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
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

variable (ee : Q e e) (ff : Q f f)
variable (off : ∀ a, Contact.A Q e a → ¬ Q f a)
variable (back : ∀ a, Contact.A Q f a → ¬ Q e a)
variable (test : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a)
include ee ff off back test

/-- On the silent side of the observed direction we can already
    classify rows. The polar itself has no test supplied. -/
theorem pencil_side (quiet : ∀ a, Contact.A Q e a → ¬ Q x a) :
    Origin Q x ∨ ∃ t, Q x t := by
  rcases pencil_detect bare live ee ff back test x with left|hit
  · exact .inl (bare_transverse_blank bare ee ff off quiet left)
  exact .inr hit

/-- A difference of rows agreeing along e is silent there.
    Transport only under double negation suffices against a contact. -/
theorem pencil_difference (zero : Origin Q o)
    (link : ActiveLink Q x y d o) (agree : Contact.Agree Q e x y) :
    Origin Q d ∨ ∃ t, Q d t := by
  apply pencil_side bare live ee ff off back test
  intro t et dt
  exact pencil_weak bare live ee link agree (fun h => zero t ((h t et).mp dt))

/-- To recognize the polar direction, subtract the polar itself.
    A nonzero difference rules out a common contact by cancellation. -/
theorem pencil_polar_axis (quiet : ∀ a, Contact.A Q e a → ¬ Q x a) :
    Contact.A Q f x := by
  obtain ⟨o,d,_,zero,link,_⟩ := (bare x f f).mp ff
  have same : Contact.Agree Q e x f := fun a ea =>
    ⟨fun xa => (quiet a ea xa).elim,fun fa => (off a ea fa).elim⟩
  rcases pencil_difference bare live ee ff off back test zero link same with blank|⟨t,dt⟩
  · exact .inl ((projection_zero bare zero link).mp blank)
  exact .inr (fun ⟨_,fa,xa⟩ => (projection_zero bare zero link).mpr
    (bare_silent_meet bare ee quiet off xa fa) t dt)

/-- On a column z where e has a contact, z minus e is perpendicular
    to e. If it is live we reconstruct z from its two readings, using
    an intersection with the original column e. -/
theorem pencil_cross (ez : Q e z) (ne : ¬ Contact.Row Q z e) :
    ∃ v, Contact.A Q f v ∧ Q z v := by
  have sym := bare_symmetric bare
  obtain ⟨o,d,_,zero,link,_⟩ := (bare z e e).mp ee
  have same := bare_meeting_reading bare (sym _ _ ez) ee
  have quiet : ∀ a, Contact.A Q e a → ¬ Q d a :=
    fun a ea da => pencil_weak bare live ee link same (fun h => zero a ((h a ea).mp da))
  have fd := pencil_polar_axis bare live ee ff off back test quiet
  obtain ⟨t,dt⟩ := (pencil_side bare live ee ff off back test quiet).resolve_left
    (fun zd => ne ((projection_zero bare zero link).mp zd))
  obtain ⟨v,fv,dv⟩ := pencil_move_hit bare live ff fd dt (.inl am_refl) ff
  obtain ⟨w,ew,vw⟩ := pencil_common_contact bare live (pencil_common bare live)
    ee ff back test (.inl am_refl) ee fd (sym _ _ dv)
  have other : ActiveLink Q w e d o := fun _ good =>
    good f ff e e ee back f w e d o (fun no => no f (.inl am_refl) ff)
      (bare_meeting_reading bare (sym _ _ ew) ee) fd
      (.inr (fun ⟨a,_,oa⟩ => zero a oa))
      (pencil_agree_hit bare live ff fv (sym _ _ vw) dv)
      (fun a fa => ⟨fun ea => (back a fa ea).elim,fun oa => (zero a oa).elim⟩)
  have row := projection_unique bare (active_rev link) (active_rev other)
  exact ⟨v,fv,(row v).mpr (sym _ _ vw)⟩

/-- The polar row has a decision at every unit without being tested.
    When e sees k, compare the witnessing column to e by subtraction. -/
theorem pencil_second : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q f a) ∨ ∃ a, Contact.A Q k a ∧ Q f a := by
  have sym := bare_symmetric bare
  intro k kk
  rcases test k kk with silent|⟨z,kz,ez⟩
  · have fk := pencil_polar_axis bare live ee ff off back test (x:=k)
      (fun a ea ka => by
        obtain ⟨b,kb,eb⟩ := pencil_reciprocal bare live ee ea ka
        exact silent b kb eb)
    exact .inr ⟨f,local_incidence fk,ff⟩
  obtain ⟨o,d,_,zero,link,_⟩ := (bare z e e).mp ee
  rcases pencil_difference bare live ee ff off back test zero link
    (bare_meeting_reading bare (sym _ _ ez) ee) with blank|⟨t,dt⟩
  · have ke := views_replace kz ((projection_zero bare zero link).mp blank)
    obtain ⟨_,_,p,m⟩ := overlap_reach live sym kk ke ee
    exact .inl (fun a ka => off a (local_incidence ((p.1.2.2 m a).mp (local_incidence ka))))
  obtain ⟨v,fv,zv⟩ := pencil_cross bare live ee ff off back test ez
    (fun r => (projection_zero bare zero link).mpr r t dt)
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym ff fv (sym _ _ zv)
  obtain ⟨a,az⟩ := p.2.1.2.1 z
  exact .inr ⟨a,(p.2.1.2.2 az k).mpr kz,(p.2.2 m az).mpr (sym _ _ zv)⟩

omit ff off back in
/-- From one fixed row tested against units to every row tested
    against every unit. The second reference is obtained internally. -/
theorem pencil_all (kk : Q k k) (x : X) :
    (∀ t, Contact.A Q k t → ¬ Q x t) ∨ ∃ t, Contact.A Q k t ∧ Q x t := by
  obtain ⟨f,ff,off,back⟩ := overlap_perpendicular bare live ee
  have second := pencil_second bare live ee ff off back test
  have total := pencil_support bare live ee ff off back test second
  exact pencil_interpolate bare live (pencil_common bare live)
    (fun _ _ _ _ _ h => pencil_weak bare live h) total ee ff off back test second kk x

#print axioms pencil_side
#print axioms pencil_difference
#print axioms pencil_polar_axis
#print axioms pencil_cross
#print axioms pencil_second
#print axioms pencil_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
