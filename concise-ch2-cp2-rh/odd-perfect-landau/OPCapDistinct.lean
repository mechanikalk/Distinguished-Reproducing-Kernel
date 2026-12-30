import OPCapPrime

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


/-- The multiplier share divides both correction powers, but
    cannot divide any power of p. -/
theorem op_cap_distinct {G B C H H' : X} (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pc : rpow_at Q e o p c C)
    (pv : ¬ CountDvd Q e o p v) (hg : rc_count Q e o g)
    (ge : ¬ SameRow Q g e) (gv : CountDvd Q e o g v)
    (hh : rc_count Q e o h) (gh : am_mul Q e o g h G)
    (nu : ¬ SameRow Q u o) (gu : rpow_at Q e o g u B)
    (hu : rpow_at Q e o G u H) (hg' : am_mul Q e o H G H') :
    (¬ CountDvd Q e o B C) ∧ (¬ SameRow Q C H) ∧ ¬ SameRow Q H' e := by
  have miss : ¬ CountDvd Q e o g C := fun gc =>
    ge (op_pure_unit w hp pc hg gc (fun pg => pv (cd_trans w pg gv)))
  obtain ⟨a,ha,au⟩ := (rc_cases (rpow_count gu)).resolve_left nu
  obtain ⟨r,_,gr,_⟩ := rpow_total w (cd_axis w hg) ha
  have gb : CountDvd Q e o g B := ⟨r,op_period_power_count w hg gr,(rpow_step w gr au).mp gu⟩
  obtain ⟨s,_,hs,_⟩ := rpow_total w (cd_axis w hh) (rpow_count gu)
  have gH := cd_trans w gb ⟨s,op_period_power_count w hh hs,(rpow_product w gh gu hs).mp hu⟩
  refine ⟨fun bc => miss (cd_trans w gb bc),fun eq => miss (cd_move w gH am_refl (am_rev eq)),?_⟩
  intro eq
  obtain ⟨t,ht,gt⟩ := cd_move w (cd_trans w gH ⟨G,count_mul w hg hh gh,hg'⟩) am_refl eq
  exact ge (factor_one w hg ht gt).1

/-- Cancel the multiplier when q exceeds it. -/
theorem op_cap_strip {B Y : X} (w : rw_marked Q e o f M D P)
    (hv : rc_count Q e o v) (nv : ¬ SameRow Q v o) (hb : rc_count Q e o B)
    (hq : CountPrime Q e o q) (full : rpow_at Q e o q j Y)
    (vb : am_mul Q e o v B b) (div : CountDvd Q e o Y b) :
    Within Q e o q v ∨ CountDvd Q e o Y B := by
  rcases op_bound w hq.1 hv with qv|vq
  · exact .inl qv
  exact .inr (op_power_cancel w hq full hv hb
    (fun hit => read_no_back w vq (divisor_within w hq.1 nv hit)) vb div)

#print axioms op_cap_distinct
#print axioms op_cap_strip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
