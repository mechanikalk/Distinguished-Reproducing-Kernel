import OPGridVisible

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

/-- The exact doubled-unit contribution is bounded by one
    doubling at each step of the scan. -/
theorem op_grid_even (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (fac : OPFact Q e o k a)
    (tj : CountMultiplicity Q e o d a j) (dj : rpow_at Q e o d j b)
    (dk : rpow_at Q e o d k x) : Within Q e o b x := by
  have hd := rc_succ (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  have jk := op_grid_fact w pd (rpow_count dk) fac tj (count_one w) two am_one_left
  obtain ⟨i,hi,ji⟩ := jk
  obtain ⟨u,_,di,_⟩ := rpow_total w (cd_axis w hd) hi
  exact divisor_within w (op_period_power_count w hd dj) (op_pow_live w pd.2.1 dk)
    ⟨u,op_period_power_count w hd di,(rpow_add_iff w dj di ji).mp dk⟩

#print axioms op_grid_even
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
