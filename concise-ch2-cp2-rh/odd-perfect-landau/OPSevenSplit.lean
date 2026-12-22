import OPSevenGap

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

/-- Outside the unit case, both j and the quotient of v
    by A are proper odd multiples when r misses p+1. -/
theorem op_seven_split {L N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e L) (five : IntrinsicSum Q t d l)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (ob : ¬ CountDvd Q e o d b) (hp : CountPrime Q e o p)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v) (div : CountDvd Q e o j v)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z) (az : CountDvd Q e o a z)
    (jv : am_mul Q e o j v u) (tt : am_mul Q e o t t N) (na : am_mul Q e o N a c) :
    Within Q e o c u ∨ SameRow Q j e ∧ CountDvd Q e o a v := by
  rcases cd_decide w hr.1 (rc_succ hp.1 pe) with rq|miss
  · exact .inl (op_seven_gap w two three four five hr odd pow power ob hp hj pj hv ov div pe qv az jv rq tt na)
  have av := op_power_cancel w hr pow (rc_succ hp.1 pe) hv miss qv az
  have ha := (count_read_counts w power.2).1
  have hd := rc_succ (count_one w) two
  rcases hs_row_cases w j e with je|nj
  · exact .inr ⟨je,av⟩
  have diff : ¬ SameRow Q v a := by
    intro va
    have free : ¬ CountDvd Q e o r e := by
      rintro ⟨i',hi,ri⟩
      exact hr.2.2.1 (factor_one w hr.1 hi ri).1
    have ae := am_one_right w (cd_axis w ha)
    have rb := (op_chain_product w hr pow free ae power (readings_unit w).1 power).1
    exact nj (op_pure_unit w hr pow hj (cd_move w div am_refl va)
      (fun hit => rb (cd_trans w hit ⟨p,hp.1,aq_comm w pj (cd_axis w hj)⟩)))
  have ht := rc_succ hd three
  have oj : ¬ CountDvd Q e o d j := fun dj => ov (cd_trans w dj div)
  have tj := op_odd_multiple w two three (count_one w) oj ⟨j,hj,am_one_left⟩
    nj (am_one_right w (cd_axis w ht))
  obtain ⟨i,hi,ta⟩ := cd_mul w ht ha
  have iv := op_odd_multiple w two three ha ov av diff ta
  exact .inl (op_mul_limits w hj hi tj iv (op_reassociate w tt ta na) jv)

#print axioms op_seven_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
