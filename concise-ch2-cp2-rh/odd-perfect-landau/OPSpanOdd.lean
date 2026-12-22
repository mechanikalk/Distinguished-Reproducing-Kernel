import OPSpanGrowth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The reading at S² is S(S+1)+1, strictly below (S+1)².
    A square root at most S would give at most S(S+1), and a larger
    root would give at least (S+1)². Thus a power reading has odd exponent. -/
theorem op_span_odd {S R : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hS : CountPrime Q e o S) (hp : CountPrime Q e o p)
    (ss : am_mul Q e o S S R) (read : DivisorRead Q e o R i b)
    (pow : rpow_at Q e o p h b) : ¬ CountDvd Q e o d h := by
  rintro ⟨k,hk,dk⟩
  obtain ⟨x,_,half,_⟩ := rpow_total w (cd_axis w hp.1) hk
  have hx := op_period_power_count w hp.1 half
  have xx := (rpow_add_iff w half half ((ri_double w two).mp dk)).mp pow
  obtain ⟨z,se⟩ := (an_group w).reversible.toProbeSum.total S e
  have hz := rc_succ hS.1 se
  obtain ⟨t,_,zz⟩ := cd_mul w hz hz
  have square := rpow_succ (rpow_one w (cd_axis w hS.1)) two ss
  obtain ⟨bt,u,sz,ue⟩ := op_square_pred w two hS square read se zz
  rcases op_bound w hx hS.1 with xs|⟨g,hg,ng,sg⟩
  · have xz := within_trans w xs (show Within Q e o S z from ⟨e,count_one w,se⟩)
    exact read_no_back w ⟨e,count_one w,am_one_live w,ue⟩
      (op_mul_limits w hS.1 hx xs xz xx sz)
  obtain ⟨a,ha,ae⟩ := (rc_cases hg).resolve_left ng
  have zx := (op_shift w se sg).mpr ⟨a,ha,an_swap w ae⟩
  exact read_no_back w bt (op_mul_limits w hx hz zx zx zz xx)

/-- An odd divisor of a doubled count already divides the half. -/
theorem op_span_half {L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hh : rc_count Q e o h) (hj : rc_count Q e o j)
    (odd : ¬ CountDvd Q e o d h) (div : CountDvd Q e o h L)
    (jj : IntrinsicSum Q j j L) : CountDvd Q e o h j := by
  have one := count_one w
  have pd : CountPrime Q e o d :=
    ⟨rc_succ one two,roc_live w one two,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hk => factor_two w hi hk two⟩
  exact op_peel w pd hj ((ri_double w two).mpr jj) hh odd div

#print axioms op_span_odd
#print axioms op_span_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
