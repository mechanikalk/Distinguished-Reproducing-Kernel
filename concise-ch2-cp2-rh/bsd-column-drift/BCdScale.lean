import BMdSlice1
import BAFold

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k n x y : X} {F : X → X → Prop}

/-- The entrywise multiple used in the depth scans. -/
def BCdScale (Q : X → X → Prop) (e o k : X) (F : X → X → Prop) (i v : X) : Prop :=
  ∃ u, F i u ∧ am_mul Q e o k u v

theorem bcd_scale (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hk : rc_count Q e o k) :
    BOData Q e o (BCdScale Q e o k F) :=
  bmd_slice_data w data hk

/-- Use the given representative of the scaled total. -/
theorem bcd_scale_scan (w : rw_marked Q e o f M D P)
    (_data : BOData Q e o F) (hk : rc_count Q e o k)
    (scan : BOScan Q e o F o n x) (kx : am_mul Q e o k x y) :
    BOScan Q e o (BCdScale Q e o k F) o n y := by
  obtain ⟨_,prod,scaled⟩ := bmd_slice_scan w hk scan
  exact ba_fold_move w scaled (am_congr w prod kx am_refl am_refl)

#print axioms BCdScale
#print axioms bcd_scale
#print axioms bcd_scale_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
