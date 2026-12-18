import RHCalibrationPrecision

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {R : X → X → Prop} {E F U V : X → X → X → Prop}



/-- The hypothesis is the old row criterion. Neither separation
    of names nor a field nor an independently supplied table occurs. -/
theorem calibration_rows (h : Concise.ContactInput.rows Q) :
    ∃ e, rax_solution Q e (CalFirst (Contact.Agree Q) e) (CalSecond (Contact.Agree Q) e) := by
  obtain ⟨e,mark⟩ := rw_literal.mp h
  obtain ⟨K,L,s⟩ := un_support.mp mark
  have ei : CalRow (Contact.Agree Q) e e := fun _ _ _ => Iff.rfl
  obtain ⟨k,l⟩ := calibration_return s (fun _ _ _ => Iff.rfl) ei
  exact ⟨e,hs_replace_tables s k l⟩

/-- Re-enter on either face. The recorded statements include the
    condition on competing solutions, with all its premises intact. -/
theorem calibration_record (s : rax_solution Q e K L) :
    hs_member K L (
      (∀ k x, Contact.A (Links K) k x ↔ Contact.A (Links L) k x) ∧
      (∀ k x y, Contact.Agree (Links K) k x y ↔ Contact.Agree (Links L) k x y) ∧
      ¬ Links K e e ∧ Links L e e ∧
      (∀ R, (rw_at R e ∧ ∀ k x y, Contact.Agree R k x y ↔ Contact.Agree Q k x y) ↔
        Equivalent R (Links K) ∨ Equivalent R (Links L)) ∧
      (∀ R, rw_at R e → (∀ k x y, Contact.Agree R k x y ↔ Contact.Agree Q k x y) →
        (R e e ↔ Equivalent R (Links L)) ∧ (¬ R e e ↔ Equivalent R (Links K))) ∧
      ∀ U, U=K ∨ U=L →
        (∀ x y z, RecoverFirst U x y z ↔ K x y z) ∧
        (∀ x y z, RecoverSecond U x y z ↔ L x y z) ∧
        rax_solution Q e (RecoverFirst U) (RecoverSecond U) ∧
        (∀ x y z, RecoverFirst (RecoverSecond U) x y z ↔ K x y z) ∧
        (∀ x y z, RecoverSecond (RecoverFirst U) x y z ↔ L x y z)) := by
  obtain ⟨axes,read,off,onL⟩ := calibration_faces s
  refine (hs_member_rule s _).mp ⟨axes,read,off,onL,fun _ => calibration_fibre s,
    fun _ => calibration_sign s,?_⟩
  intro U which
  obtain ⟨k,l⟩ := calibration_one s which
  exact ⟨k,l,calibration_repeat s which⟩

/-- Recover the calibrated pair and its statement from the longer
    condition. The original input has no supplied mark or table. -/
theorem calibration_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e K L, rax_solution Q e K L ∧
      hs_member K L (Concise.ContactInput.datum Q ∧
        (∀ U, U=K ∨ U=L →
          (∀ x y z, RecoverFirst U x y z ↔ K x y z) ∧
          (∀ x y z, RecoverSecond U x y z ↔ L x y z)) ∧
        (∀ k x y, Contact.Agree (Links K) k x y ↔ Contact.Agree (Links L) k x y) ∧
        ¬ Links K e e ∧ Links L e e) := by
  obtain ⟨e,_,mark,_,_⟩ := calibration_datum.mp h
  obtain ⟨i,s⟩ := calibration_rows (rw_literal.mpr ⟨e,mark⟩)
  obtain ⟨_,read,off,onL,_,_,run⟩ := hs_member_read (calibration_record s)
  refine ⟨i,_,_,s,(hs_member_rule s _).mp ⟨h,?_,read,off,onL⟩⟩
  intro U side
  obtain ⟨k,l,_⟩ := run U side
  exact ⟨k,l⟩

/-- Closed existence. The proof constructs an instance rather than
    inferring the longer condition for an arbitrary relation. -/
theorem calibration_model :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      rax_solution Q e K L ∧
      hs_member K L (Concise.ContactInput.datum Q ∧
        (∀ U, U=K ∨ U=L →
          (∀ x y z, RecoverFirst U x y z ↔ K x y z) ∧
          (∀ x y z, RecoverSecond U x y z ↔ L x y z)) ∧
        (∀ k x y, Contact.Agree (Links K) k x y ↔ Contact.Agree (Links L) k x y) ∧
        ¬ Links K e e ∧ Links L e e) := by
  obtain ⟨X,Q,_,_,_,h,_⟩ := hs_response_exists
  exact ⟨X,Q,calibration_from_datum h⟩

#print axioms calibration_rows
#print axioms calibration_record
#print axioms calibration_from_datum
#print axioms calibration_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
