import OPSeptCap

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

/-- The second square is divisible by S². This puts S in the
    original reading and bounds the residual square by (S j)². -/
theorem op_sept_bound {S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hS : CountPrime Q e o S)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (first : DivisorRead Q e o a h b) (sb : am_mul Q e o S b z)
    (mm : IntrinsicSum Q m m z) (om : ¬ CountDvd Q e o d m)
    (ke : IntrinsicSum Q k e j) (sj : am_mul Q e o S j l) (ll : am_mul Q e o l l n)
    (base : DivisorRead Q e o v c s) (vm : CountDvd Q e o v m)
    (sv : CountDvd Q e o S v) (hy : rc_count Q e o y) (yy : am_mul Q e o y y v)
    (sa : CountDvd Q e o s a) (ss : am_mul Q e o S S i) :
    Within Q e o i s ∧ Within Q e o v n := by
  have sy := (count_euclid w hS hy hy yy sv).elim (fun u => u) (fun u => u)
  have iv := op_pair_dvd w hS.1 hy sy sy ss yy
  have vz := cd_add w vm vm mm
  have hit := op_unscale w hS.2.1 hS.1 ss sb (cd_trans w iv vz)
  obtain ⟨r,x,pr,ex,zx⟩ := op_sept_repeat w hS hp pow first sb hit ke sj
  have ov : ¬ CountDvd Q e o d v := fun dv => om (cd_trans w dv vm)
  have vn := op_stair_square w two hp pow base sa ov hy yy pr ex (cd_trans w vz zx) ll
  have nl := aq_live w sj hS.2.1 (roc_live w (rpow_count pow) ke)
  exact ⟨within_trans w (divisor_within w (count_mul w hS.1 hS.1 ss) base.1 iv)
    (op_sum_bound w base),divisor_within w (count_mul w hy hy yy) (aq_live w ll nl nl) vn⟩

#print axioms op_sept_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
