import RHCalibrationPairing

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

/-- Form the cube of the unit translated by a scalar reading. -/
def CalShift (A : X → X → Prop) (E : X → X → X → Prop) (e o a z : X) :=
  ∃ b c, CalAdd A E e a b ∧ CalMul A E e o b b c ∧ CalMul A E e o b c z

/-- Reciprocal on nonzero rows, extended by zero at the pole. -/
def CalRecip (A : X → X → Prop) (E : X → X → X → Prop) (e o a z : X) :=
  (CalRow E a o ∧ CalRow E z o) ∨ CalMul A E e o a z e

/-- The two tables use the same directions, comparisons and marks. -/
def CalCompact (A : X → X → Prop) (E : X → X → X → Prop) (e o x y z : X) :=
  ∃ a, CalValue A E e o x y a ∧ CalShift A E e o a z

def CalPartner (A : X → X → Prop) (E : X → X → X → Prop) (e o x y z : X) :=
  ∃ a b c, CalValue A E e o x y a ∧ CalAdd A E a b o ∧
    CalShift A E e o b c ∧ CalRecip A E e o c z

theorem calibration_shift (w : rw_marked Q e o f M D P) :
    CalShift (Contact.A Q) (Contact.Agree Q) e o a z ↔ ac_shift Q e o a z :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr (calibration_add w) (and_congr (calibration_mul w) (calibration_mul w))

theorem calibration_recip (w : rw_marked Q e o f M D P) :
    CalRecip (Contact.A Q) (Contact.Agree Q) e o a z ↔ ac_recip Q e o a z :=
  or_congr (and_congr calibration_row calibration_row) (calibration_mul w)

theorem calibration_compact (w : rw_marked Q e o f M D P) :
    CalCompact (Contact.A Q) (Contact.Agree Q) e o x y z ↔ ac_compact Q e o x y z :=
  exists_congr fun _ => and_congr (calibration_value w) (calibration_shift w)

theorem calibration_partner (w : rw_marked Q e o f M D P) :
    CalPartner (Contact.A Q) (Contact.Agree Q) e o x y z ↔ ac_partner Q e o x y z :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (calibration_value w) (and_congr (calibration_add w)
      (and_congr (calibration_shift w) (calibration_recip w)))

#print axioms CalShift
#print axioms CalRecip
#print axioms CalCompact
#print axioms CalPartner
#print axioms calibration_shift
#print axioms calibration_recip
#print axioms calibration_compact
#print axioms calibration_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
