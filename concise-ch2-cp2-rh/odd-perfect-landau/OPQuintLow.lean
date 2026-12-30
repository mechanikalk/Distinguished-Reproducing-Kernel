import OPQuintFinish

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

/-- When the mixed reading is exactly five times r,
    twice four times the predecessor of q lies below r. -/
theorem op_quint_low {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hr : CountPrime Q e o r) (hq : CountPrime Q e o q) (low : Within Q e o F q)
    (full : rpow_at Q e o q l y) (scan : DivisorRead Q e o y i b) (fr : am_mul Q e o F r b)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q)
    (lh : am_mul Q e o l h v) (vv : IntrinsicSum Q v v z) : Smaller Q e o z r := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have hf := op_five_prime w two three four five
  obtain ⟨a,ha,qq⟩ := cd_mul w hq.1 hq.1
  have sq := rpow_succ (rpow_one w (cd_axis w hq.1)) two qq
  have aa := (rpow_add_iff w sq sq ((ri_double w two).mp (op_four w two three four))).mp full
  have lq := within_trans w ⟨e,one,five⟩ low
  have dq := within_trans w ⟨d,hd,az_rotate w three two four⟩ lq
  have va := op_mul_limits w hq.1 hh lq ⟨e,one,he⟩ lh qq
  obtain ⟨j,hj,fd⟩ := cd_mul w hf.1 hd
  have ja := op_mul_limits w hq.1 hd low dq fd qq
  have hv := count_mul w hl hh lh
  obtain ⟨p,_,jv⟩ := cd_mul w hj hv
  have py := op_mul_limits w ha hv ja va jv aa
  have fz := op_reassociate w fd ((ri_double w two).mpr vv) jv
  exact (op_bound w hr.1 (count_add w hv hv vv)).resolve_left (fun rz =>
    read_no_back w ((op_repeated_scan w hq full scan).1 (roc_live w ht four))
      (within_trans w (op_within_mul w hf.1 rz fr fz) py))

#print axioms op_quint_low
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
