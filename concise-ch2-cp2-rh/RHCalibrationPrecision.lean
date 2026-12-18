import RHCalibrationFibre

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



/-- Agreeing names already give competing return values at the
    reference. This direction needs no geometric predicate. -/
theorem calibration_alias (a₀ : Contact.A Q e x) (row : Contact.Row Q y x) (o : X) :
    CalValue (Contact.A Q) (Contact.Agree Q) e o x e y := by
  have ay := frame_direction.mpr (am_along (frame_direction.mp a₀) (am_rev row))
  exact ⟨ay,x,e,x,
    fun _ t _ => row t,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

theorem calibration_precision
    (precise : ∀ x y z, CalValue (Contact.A Q) (Contact.Agree Q) e o x e y →
      CalValue (Contact.A Q) (Contact.Agree Q) e o x e z → y=z) :
    DistinctAxis Q e := by
  intro x y rx row
  have a₀ := frame_direction.mpr (rw_align rx)
  exact precise x y x (calibration_alias a₀ row o) (calibration_alias a₀ am_refl o)

/-- The exact-name requirement can be isolated at one column.
    Row-based recovery itself permits different names of one value. -/
theorem calibration_precision_iff (w : rw_marked Q e o f M D P) :
    DistinctAxis Q e ↔ ∀ x y z,
      CalValue (Contact.A Q) (Contact.Agree Q) e o x e y →
      CalValue (Contact.A Q) (Contact.Agree Q) e o x e z → y=z := by
  refine ⟨?_,calibration_precision⟩
  intro pin x y z h k
  have r := (calibration_value w).mp h
  have t := (calibration_value w).mp k
  exact pin (rw_exact pin t.1) (ap_unique w r t)

/-- No extra scalar-name condition is needed once a successful
    row reconstruction returns a single value against the unit. -/
theorem calibration_datum :
    Concise.ContactInput.datum Q ↔ ∃ e o, rw_at Q e ∧ Origin Q o ∧
      ∀ x y z, CalValue (Contact.A Q) (Contact.Agree Q) e o x e y →
        CalValue (Contact.A Q) (Contact.Agree Q) e o x e z → y=z := by
  constructor
  · intro h
    obtain ⟨e,⟨o,f,M,D,P,w⟩,pin⟩ := rw_comparison.mp (op_prior.mpr h)
    exact ⟨e,o,⟨o,f,M,D,P,w⟩,ra_origin w,(calibration_precision_iff w).mp pin⟩
  rintro ⟨e,_,atE,_,only⟩
  exact op_prior.mp (rw_comparison.mpr ⟨e,atE,calibration_precision only⟩)

#print axioms calibration_alias
#print axioms calibration_precision
#print axioms calibration_precision_iff
#print axioms calibration_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
