import OPMixedGap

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

/-- Removing two copies from a proper odd multiple leaves an odd multiple. -/
theorem op_mixed_multiple (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (five : IntrinsicSum Q t d l)
    (ha : rc_count Q e o a) (ov : ¬ CountDvd Q e o d v)
    (av : CountDvd Q e o a v) (fa : am_mul Q e o l a c) :
    Within Q e o c v ∨ SameRow Q v a ∨ ∃ b, am_mul Q e o t a b ∧ SameRow Q v b := by
  rcases hs_row_cases w v a with va|diff
  · exact .inr (.inl va)
  have hd := rc_succ (count_one w) two
  obtain ⟨x,_,da⟩ := cd_mul w hd ha
  obtain ⟨b,_,ta⟩ := cd_mul w (rc_succ hd three) ha
  obtain ⟨y,hy,xy⟩ := op_twice w ha (fun vo => ov (cd_zero w hd vo)) av diff
    ((ri_double w two).mp da)
  rcases hs_row_cases w y a with ya|ne
  · exact .inr (.inr ⟨b,ta,(an_group w).single ((ag_rows w am_refl ya am_refl).mp xy)
      (ad_right w (an_group w) three da am_one_left ta)⟩)
  have ay := cd_diff w ha hy ⟨d,hd,aq_comm w da (cd_axis w ha)⟩ av xy
  have oy : ¬ CountDvd Q e o d y := fun dy => ov (cd_add w ⟨a,ha,da⟩ dy xy)
  exact .inl ((op_shift w (ad_right w (an_group w) (an_swap w five) da ta fa) xy).mpr
    (op_odd_multiple w two three ha oy ay ne ta))

/-- Below five copies j is one and v equals a or three times a. -/
theorem op_mixed_five (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (five : IntrinsicSum Q t d l)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (ob : ¬ CountDvd Q e o d b) (hp : CountPrime Q e o p)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v) (div : CountDvd Q e o j v)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z) (az : CountDvd Q e o a z)
    (jv : am_mul Q e o j v u) (fa : am_mul Q e o l a c) :
    Within Q e o c u ∨ SameRow Q j e ∧
      (SameRow Q v a ∨ ∃ b, am_mul Q e o t a b ∧ SameRow Q v b) := by
  rcases cd_decide w hr.1 (rc_succ hp.1 pe) with rq|miss
  · exact .inl (op_mixed_gap w two three five hr odd pow power ob hp hj pj hv ov div pe qv az jv rq fa)
  have av := op_power_cancel w hr pow (rc_succ hp.1 pe) hv miss qv az
  have ha := (count_read_counts w power.2).1
  have hd := rc_succ (count_one w) two
  have nv : ¬ SameRow Q v o := fun vo => ov (cd_zero w hd vo)
  have vj := aq_comm w jv (cd_axis w hv)
  have nu := aq_live w jv (fun jo => ov (cd_trans w (cd_zero w hd jo) div)) nv
  rcases hs_row_cases w j e with je|nj
  · rcases op_mixed_multiple w two three five ha ov av fa with cv|small
    · exact .inl (within_trans w cv (divisor_within w hv nu ⟨j,hj,vj⟩))
    exact .inr ⟨je,small⟩
  have diff : ¬ SameRow Q v a := by
    intro va
    have free : ¬ CountDvd Q e o r e := by
      rintro ⟨i,hi,ri⟩
      exact hr.2.2.1 (factor_one w hr.1 hi ri).1
    have ae := am_one_right w (cd_axis w ha)
    have rb := (op_chain_product w hr pow free ae power (readings_unit w).1 power).1
    exact nj (op_pure_unit w hr pow hj (cd_move w div am_refl va)
      (fun hit => rb (cd_trans w hit ⟨p,hp.1,aq_comm w pj (cd_axis w hj)⟩)))
  have uv : ¬ SameRow Q u v := fun eq => nj ((am_cancel w nv vj
    (am_one_right w (cd_axis w hv))).mpr eq)
  obtain ⟨x,_,ta⟩ := cd_mul w (rc_succ hd three) ha
  obtain ⟨y,vv⟩ := (an_group w).reversible.toProbeSum.total v v
  exact .inl (op_mixed_bound w two three five ha ta fa (op_odd_multiple w two three ha ov av diff ta)
    vv (op_twice w hv nu ⟨j,hj,vj⟩ uv vv))

#print axioms op_mixed_multiple
#print axioms op_mixed_five
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
