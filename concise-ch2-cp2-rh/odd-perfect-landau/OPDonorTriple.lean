import OPDonorDifference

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

/-- The only way to avoid three copies in jv is a single
    exact donor with unit multiplier. -/
theorem op_donor_triple (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (ob : ¬ CountDvd Q e o d b) (hp : CountPrime Q e o p)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v) (div : CountDvd Q e o j v)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z) (az : CountDvd Q e o a z)
    (jv : am_mul Q e o j v u)
    (ta : am_mul Q e o t a c) :
    Within Q e o c u ∨ (SameRow Q j e ∧ SameRow Q a v) := by
  rcases cd_decide w hr.1 (rc_succ hp.1 pe) with rq|miss
  · exact .inl (op_donor_difference w two three hr odd pow power ob hp hj pj hv ov div pe qv az jv rq ta)
  have av := op_power_cancel w hr pow (rc_succ hp.1 pe) hv miss qv az
  have hd := rc_succ (count_one w) two
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hk => factor_two w hi hk two⟩
  have ou : ¬ CountDvd Q e o d u := fun du =>
    ov (cd_trans w ((count_euclid w pd hj hv jv du).resolve_right ov) div)
  have vu : CountDvd Q e o v u := ⟨j,hj,aq_comm w jv (cd_axis w hv)⟩
  rcases hs_row_cases w u a with eq|diff
  · have nv : ¬ SameRow Q v o := fun vo => ov (cd_zero w hd vo)
    have va := cd_antisymm w (cd_move w vu am_refl eq) av
    have uv := am_trans eq (am_rev va)
    exact .inr ⟨(am_cancel w nv (aq_comm w jv (cd_axis w hv))
      (am_one_right w (cd_axis w hv))).mpr uv,am_rev va⟩
  exact .inl (op_odd_multiple w two three (count_read_counts w power.2).1 ou
    (cd_trans w av vu) diff ta)

#print axioms op_donor_triple
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
