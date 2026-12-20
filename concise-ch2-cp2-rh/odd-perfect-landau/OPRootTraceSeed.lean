import OPRootTraceStep

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- At exponent zero both offsets are one. Every row can
    start with weight zero, so the totals are zero and m. -/
theorem op_root_seed (w : rw_marked Q e o f M D P)
    (hq : rc_count Q e o q) (hz : rc_count Q e o z) (pe : SameRow Q p e)
    (be : SameRow Q b e) (hm : rc_count Q e o m) :
    OPRootTrace Q e o q z p b m o m := by
  refine rc_induct hm (fun i => OPRootTrace Q e o q z p b i o i) ?_ ?_
  · exact fun i io _ base _ => base i o i io am_refl io
  intro i j hi prev ie
  obtain ⟨a,_,qi,_⟩ := rpow_total w (cd_axis w hq) hi
  have pi' := rpow_move w (rpow_unit w hi) (am_rev pe) am_refl am_refl
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have line : OPRootLine Q e o a z b e o :=
    ⟨rc_null am_refl,o,o,e,am_zero_right w (cd_axis w (op_period_power_count w hq qi)),
      am_zero_right w (cd_axis w hz),(ag_rows w am_refl be am_refl).mpr (zero e).1,(zero e).1⟩
  exact op_root_push prev ie qi pi' line (zero o).2 ie

#print axioms op_root_seed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
