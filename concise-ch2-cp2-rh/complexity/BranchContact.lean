import RHPolarSelection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

/-- A positive entry fixes the value of the recovered pairing at the
    unit. This holds even though the output may have many names. -/
theorem branch_entry (w : rw_marked Q e o f M D P) (ee : Q e e) (x y : X) :
    Q x y ↔ ap_value Q e o x y e := by
  constructor
  · intro xy
    obtain ⟨a,h,_⟩ := ap_total w x y
    have ae := (ap_contact h).mp xy
    have pin : SameRow Q a e :=
      (frame_direction.mpr h.1).resolve_right (fun no => no ⟨e,ee,ae⟩)
    exact ap_compat w h am_refl am_refl pin
  exact fun h => (ap_contact h).mpr ee

/-- Compare two recovered rows, without a decision procedure on names. -/
theorem branch_cases (w : rw_marked Q e o f M D P) (ee : Q e e) (x y : X) :
    Q x y ∨ ¬ Q x y := by
  obtain ⟨a,h,_⟩ := ap_total w x y
  rcases hs_row_cases w a e with same|apart
  · exact .inl ((branch_entry w ee x y).mpr (ap_compat w h am_refl am_refl same))
  exact .inr (fun xy => apart (ap_unique w h ((branch_entry w ee x y).mp xy)))

/-- Two different rows have at most one common contact row. -/
theorem branch_unique (w : rw_marked Q e o f M D P) (ee : Q e e)
    (apart : ¬ SameRow Q x y) (xt : Q x t) (yt : Q y t) (xu : Q x u) (yu : Q y u) :
    SameRow Q t u := by
  rcases hs_row_cases w t u with same|diff
  · exact same
  apply False.elim
  apply apart
  intro i
  constructor
  · intro xi
    exact (branch_cases w ee y i).resolve_right (fun miss =>
      diff (rd_common w xi miss xt yt xu yu))
  intro yi
  exact (branch_cases w ee x i).resolve_right (fun miss =>
    diff (rd_common w yi miss yt xt yu xu))

/-- The direction test from the original datum supplies
    the existence test without a search over candidate names. -/
theorem branch_single (w : rw_marked Q e o f M D P) (ee : Q e e) (x y : X) :
    ¬ Contact.A Q x y →
    ∃ t, Q x t ∧ Q y t ∧ ∀ u, Q x u → Q y u → SameRow Q t u := by
  intro transverse
  obtain ⟨t,xt,yt⟩ := (self_dichotomy w x y).resolve_left transverse
  exact ⟨t,xt,yt,fun _ => branch_unique w ee (fun h => transverse (.inl (am_rev h))) xt yt⟩

#print axioms branch_entry
#print axioms branch_cases
#print axioms branch_unique
#print axioms branch_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
