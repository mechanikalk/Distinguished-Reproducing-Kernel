import OPCarryEven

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

/-- The even candidate is impossible too. A contribution
    from two makes r+1 divisible by four, hence also p−1.
    But p+1 is twice a multiple of two. -/
theorem op_carry_parity (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (rd : ¬ CountDvd Q e o r d) (pow : rpow_at Q e o r k a)
    (first : DivisorRead Q e o a h b) (bp : SameRow Q b p)
    (hx : rc_count Q e o x) (pe : IntrinsicSum Q p e n) (xx : IntrinsicSum Q x x n)
    (hq : CountPrime Q e o q) (qx : CountDvd Q e o q x)
    (qj : rpow_at Q e o q j y) (nj : ¬ SameRow Q j o)
    (left : DivisorRead Q e o y i v) (vr : SameRow Q v r) :
    ¬ CountDvd Q e o d q := by
  intro dq
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have de : ¬ SameRow Q d e := fun eq => am_one_live w (rc_injective w two
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  have unit : ¬ CountDvd Q e o d e := by
    rintro ⟨j,hj,dj⟩
    exact de (factor_one w hd hj dj).1
  have odd : ¬ CountDvd Q e o d r := by
    rintro ⟨j,hj,dj⟩
    have je := (hr.2.2.2 d j hd hj dj).resolve_left de
    exact rd (cd_move w (cd_self w hr.1) am_refl
      (am_congr w dj (am_one_right w (cd_axis w hd)) am_refl je))
  have dx := cd_trans w dq qx
  have dn := cd_add w dx dx xx
  have dk := (cd_decide w hd (rpow_count pow)).resolve_right (fun miss =>
    unit (cd_diff w hd (count_one w)
      (cd_move w ((op_power_parity w two hr odd pow first).mpr miss) am_refl bp) dn pe))
  obtain ⟨t,re⟩ := (an_group w).reversible.toProbeSum.total r e
  obtain ⟨c,hc,cc,dc⟩ := op_carry_even w two hq dq qj nj left vr re
  obtain ⟨g,_,eg,tg⟩ := op_even_return w two hr pow first bp dk re
  have gd := az_rotate w (an_swap w eg) two pe
  obtain ⟨l,hl,dd⟩ := cd_mul w hd hd
  have lt := op_pair_dvd w hd hc (cd_self w hd) dc dd ((ri_double w two).mpr cc)
  have ln := op_pair_dvd w hd hx (cd_self w hd) dx dd ((ri_double w two).mpr xx)
  have ld := cd_diff w hl hd (cd_trans w lt tg) ln gd
  exact unit (op_unscale w nd hd dd (am_one_right w (cd_axis w hd)) ld)

#print axioms op_carry_parity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
