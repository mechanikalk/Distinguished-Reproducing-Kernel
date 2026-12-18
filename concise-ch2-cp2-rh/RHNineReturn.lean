import RHNineCubic
import RHWhole

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

namespace Nine


variable {s : Bool} {x y z : Pt}

theorem nine_first : RecoverFirst (table s) x y z ↔ table false x y z := by
  constructor
  · rintro ⟨i,u,o,h,r⟩
    have ei := nine_unit.mp u
    have oo := nine_full.mp h
    subst i o
    exact nine_compact.mp r
  exact fun r => ⟨I,nine_unit.mpr rfl,O,nine_full.mpr rfl,nine_compact.mpr r⟩

theorem nine_second : RecoverSecond (table s) x y z ↔ table true x y z := by
  constructor
  · rintro ⟨i,u,o,h,r⟩
    have ei := nine_unit.mp u
    have oo := nine_full.mp h
    subst i o
    exact nine_partner.mp r
  exact fun r => ⟨I,nine_unit.mpr rfl,O,nine_full.mpr rfl,nine_partner.mpr r⟩

theorem nine_exact (s : Bool) :
    (∀ x y z, RecoverFirst (table s) x y z ↔ table false x y z) ∧
    (∀ x y z, RecoverSecond (table s) x y z ↔ table true x y z) :=
  ⟨fun _ _ _ => nine_first,fun _ _ _ => nine_second⟩

/-- A necessary consequence of the marked geometry, on its own
    directional addition graph. No distinctness of names is used. -/
theorem no_three {X : Type} {Q : X → X → Prop} {e o b : X} (atE : rw_at Q e)
    (zero : CalFull (Contact.Agree Q) o)
    (first : CalAdd (CalAxis (Contact.Agree Q)) (Contact.Agree Q) e e b)
    (last : CalAdd (CalAxis (Contact.Agree Q)) (Contact.Agree Q) e b o) : False := by
  obtain ⟨u,_,_,_,_,w⟩ := atE
  have add' := (calibration_terms w (fun _ _ _ => Iff.rfl)).1
  have two := rc_succ (count_one w) ((add' _ _ _).mp first)
  have ou := (am_is_zero w).mp ((calibration_full w).mp zero)
  have trip := (ag_rows w am_refl am_refl ou).mp ((add' _ _ _).mp last)
  exact am_one_live w (ro_proper w (roc_nonnegative w (count_one w))
    (roc_nonnegative w two) trip).1

/-- Every possible mark fails, including marks other than the unit
    that the tables actually return. -/
theorem nine_excluded (s : Bool) (e : Pt) : ¬ rw_at (Links (table s)) e :=
  fun h => no_three h (nine_full.mpr rfl) (nine_add.mpr rfl)
    (nine_add.mpr (double_back e).symm)

theorem nine_no_rows (s : Bool) : ¬ Concise.ContactInput.rows (Links (table s)) :=
  fun h => (rw_literal.mp h).elim (nine_excluded s)

theorem nine_no_datum (s : Bool) : ¬ Concise.ContactInput.datum (Links (table s)) := by
  intro h
  obtain ⟨e,w,_⟩ := rw_comparison.mp (op_prior.mpr h)
  exact nine_no_rows s (rw_literal.mpr ⟨e,w⟩)

#print axioms nine_first
#print axioms nine_second
#print axioms nine_exact
#print axioms no_three
#print axioms nine_excluded
#print axioms nine_no_rows
#print axioms nine_no_datum
end Nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
