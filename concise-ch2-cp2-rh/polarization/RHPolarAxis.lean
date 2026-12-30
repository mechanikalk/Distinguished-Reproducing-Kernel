import RHPolarRead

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
variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

/-- Two independent additions preserve a common reading. -/
theorem polar_agree_sum (hit : ∃ i j, Q i j) (zero : Origin Q o)
    (xy : ActiveLink Q o x y z) (ab : ActiveLink Q o a b c)
    (xa : Contact.Agree Q k x a) (yb : Contact.Agree Q k y b) :
    Contact.Agree Q k z c := by
  obtain ⟨d,xb⟩ := affine_total bare live hit total zero x b
  have read := affine_direction bare live hit total
  exact affine_chain ((read x y b z d k ⟨o,zero,xy⟩ ⟨o,zero,xb⟩).mp yb)
    ((read b x a d c k ⟨o,zero,affine_interchange bare live hit total xb⟩ ⟨o,zero,affine_interchange bare live hit total ab⟩).mp xa)

/-- The polar direction is constant on each translate of the axis.
    In particular both sums and differences stay on the axis. -/
theorem polar_axis_link (ee : Q e e) (l : ActiveLink Q a b c d)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) (ec : Contact.A Q e c) :
    Contact.A Q e d := by
  obtain ⟨f,ff,_,back⟩ := overlap_perpendicular bare live ee
  have axis := overlap_polar bare (pencil_axis live (fun _ a _ _ => total a)) ff ee back
  have same : Contact.Agree Q f a b := fun t ft =>
    ⟨fun h => ((axis a).mp ea t ft h).elim,fun h => ((axis b).mp eb t ft h).elim⟩
  have read := (pencil_agreement_all bare live (fun _ a _ _ => total a) f l).mp same
  exact (axis d).mpr (fun t ft h => (axis c).mp ec t ft ((read t ft).mpr h))

omit bare live total in
theorem polar_zero_axis (zero : Origin Q o) (e : X) : Contact.A Q e o :=
  .inr (fun ⟨i,_,oi⟩ => zero i oi)

theorem polar_axis_sum (ee : Q e e) (zero : Origin Q o)
    (xy : ActiveLink Q o x y z) (ex : Contact.A Q e x) (ey : Contact.A Q e y) :
    Contact.A Q e z :=
  polar_axis_link bare live total ee xy (polar_zero_axis zero e) ex ey

omit total in
/-- If the two references share a test, it is possible to move
    any point to the direction of the test preserving either reading. -/
theorem polar_project (zero : Origin Q o) (kt : Q k t) (x : X) :
    ¬ ¬ ∃ p, Contact.A Q t p ∧ Contact.Agree Q k x p := by
  obtain ⟨j,jj,dir⟩ := pencil_cover bare live kt
  have active : ¬ (∀ a, Contact.A Q t a → ¬ Q j a) := by
    intro silent
    exact pencil_miss bare live jj silent (.inl am_refl)
      ((dir k).mpr (.inl am_refl)) (bare_symmetric bare _ _ kt)
  intro no
  apply stable_project bare live jj zero active x
  rintro ⟨p,tp,xp⟩
  exact no ⟨p,tp,fun a ka => xp a ((dir a).mpr ka)⟩

omit live in
/-- Stability of a whole matching cell, from stability of each entry. -/
theorem polar_match (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
    (hit : ∃ i j, Q i j)
    (nn : ¬ ¬ (∀ R, SameViews Q R → (R k x ↔ R e a))) :
    ∀ R, SameViews Q R → (R k x ↔ R e a) := by
  intro R r
  exact ⟨fun rx => polar_stable bare ret total hit r
    (fun no => nn (fun v => no ((v R r).mp rx))),
    fun ra => polar_stable bare ret total hit r
    (fun no => nn (fun v => no ((v R r).mpr ra)))⟩

#print axioms polar_agree_sum
#print axioms polar_axis_link
#print axioms polar_zero_axis
#print axioms polar_axis_sum
#print axioms polar_project
#print axioms polar_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
