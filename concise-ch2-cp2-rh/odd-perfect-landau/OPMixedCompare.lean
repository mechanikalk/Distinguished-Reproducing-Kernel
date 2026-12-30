import OPMixedClose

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

/-- The geometric bound gives 2b < 3a. Multiplying by five and
    comparing 5a with jv then cancels the common j from the bound. -/
theorem op_mixed_compare (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q t d i)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (jv : am_mul Q e o j v u)
    (fa : am_mul Q e o i a c) (low : Within Q e o c u)
    (fp : am_mul Q e o i p x) (dx : am_mul Q e o d x z)
    (tv : am_mul Q e o t v y) : Smaller Q e o z y := by
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hi := count_add w ht hd five
  have ni := roc_live w (rc_succ ht four) (bezout_translate w two four five)
  obtain ⟨g,_,db⟩ := cd_mul w hd hb
  obtain ⟨n,_,ta⟩ := cd_mul w ht ha
  obtain ⟨m,hm,ib⟩ := cd_mul w hi hb
  obtain ⟨s,_,dm⟩ := cd_mul w hd hm
  obtain ⟨q,_,di⟩ := cd_mul w hd hi
  have ig := az_exchange w di (aq_comm w di (cd_axis w hi)) ib db dm
  have zj := am_compose w dx (am_compose w fp pj ib) dm
  obtain ⟨q',_,ti⟩ := cd_mul w ht hi
  obtain ⟨g',_,tc⟩ := cd_mul w ht (count_mul w hi ha fa)
  have in' := az_exchange w ti (aq_comm w ti (cd_axis w hi)) fa ta tc
  have ineq := op_growth_three_scale w hi ni
    (op_power_odd_bound w two three hr odd pow power db ta) ig in'
  obtain ⟨l',_,tj⟩ := cd_mul w ht hj
  obtain ⟨n',_,tu⟩ := cd_mul w ht (count_mul w hj hv jv)
  have jy := az_exchange w tj (aq_comm w tj (cd_axis w hj)) jv tv tu
  apply (op_bound w (count_mul w ht hv tv) (count_mul w hd (count_mul w hi hp.1 fp) dx)).resolve_left
  intro yz
  exact read_no_back w ineq (within_trans w (op_within_mul w ht low tc tu)
    (op_within_mul w hj yz jy (aq_comm w zj (cd_axis w hj))))

#print axioms op_mixed_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
