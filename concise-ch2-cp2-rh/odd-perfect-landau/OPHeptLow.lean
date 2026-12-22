import OPHeptLower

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

/-- At length seven compare fourteen times six times the
    predecessor of q with q⁴, a divisor of q⁶. The full reading
    then puts twice six times the predecessor strictly below r. -/
theorem op_hept_low {S T : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (six : IntrinsicSum Q t t S) (seven : IntrinsicSum Q t l T)
    (hr : CountPrime Q e o r) (hq : CountPrime Q e o q) (low : Within Q e o T q)
    (full : rpow_at Q e o q S y) (scan : DivisorRead Q e o y i b) (fr : am_mul Q e o T r b)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q)
    (lh : am_mul Q e o S h v) (vv : IntrinsicSum Q v v z) : Smaller Q e o z r := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hs := count_add w ht ht six
  have hf := op_seven_prime w two three four seven
  obtain ⟨a,ha,qq⟩ := cd_mul w hq.1 hq.1
  have sq := rpow_succ (rpow_one w (cd_axis w hq.1)) two qq
  obtain ⟨b',hb',aa⟩ := cd_mul w ha ha
  have fourth := rpow_add w sq sq (az_rotate w three two four) aa
  have ld := bezout_translate w (an_swap w three) four six
  have by' := divisor_within w hb' scan.1
    (show CountDvd Q e o b' y from ⟨a,ha,(rpow_add_iff w fourth sq ld).mp full⟩)
  have lq := within_trans w ⟨e,one,bezout_translate w four six seven⟩ low
  have dq := within_trans w ⟨e,one,three⟩ (within_trans w ⟨t,ht,six⟩ lq)
  have va := op_mul_limits w hq.1 hh lq ⟨e,one,he⟩ lh qq
  obtain ⟨j,hj,fd⟩ := cd_mul w hf.1 hd
  have ja := op_mul_limits w hq.1 hd low dq fd qq
  have hv := count_mul w hs hh lh
  obtain ⟨p,_,jv⟩ := cd_mul w hj hv
  have py := op_mul_limits w ha hv ja va jv aa
  have fz := op_reassociate w fd ((ri_double w two).mpr vv) jv
  have nt := roc_live w hd three
  have ns := aq_live w ((ri_double w two).mpr six) (roc_live w one two) nt
  exact (op_bound w hr.1 (count_add w hv hv vv)).resolve_left (fun rz =>
    read_no_back w ((op_repeated_scan w hq full scan).1 ns)
      (within_trans w (op_within_mul w hf.1 rz fr fz) (within_trans w py by')))

#print axioms op_hept_low
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
