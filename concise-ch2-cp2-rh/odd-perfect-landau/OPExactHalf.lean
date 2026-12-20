import OPHalfBound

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

/-- The parity of the common prime sum forces the half power.
    The half exponent is positive since a unit scan reads one. -/
theorem op_exact_half (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (hz : CountPrime Q e o z) (oz : ¬ CountDvd Q e o d z)
    (power : rpow_at Q e o z j y) (scan : DivisorRead Q e o y h b)
    (br : SameRow Q b r) :
    ∃ a u, rc_count Q e o a ∧ (¬ SameRow Q a o) ∧ am_mul Q e o d a j ∧
      rpow_at Q e o z a u ∧ am_mul Q e o u u y := by
  have hd := rc_succ (count_one w) two
  have ob : ¬ CountDvd Q e o d b := fun db => odd (cd_move w db am_refl br)
  obtain ⟨a,ha,da⟩ := (cd_decide w hd (rpow_count power)).resolve_right
    (fun miss => ob ((op_power_parity w two hz oz power scan).mpr miss))
  have na : ¬ SameRow Q a o := by
    intro ao
    have jo := (am_zero w da).mpr (.inr ao)
    have ye := rpow_congr w power (rpow_zero (cd_axis w hz.1)) am_refl jo
    exact hr.2.2.1 (am_trans (am_rev br)
      (divisor_read_unique w scan (readings_unit w).1 ye).2)
  obtain ⟨u,_,half,_⟩ := rpow_total w (cd_axis w hz.1) ha
  exact ⟨a,u,ha,na,da,half,(rpow_add_iff w half half ((ri_double w two).mp da)).mp power⟩

#print axioms op_exact_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
