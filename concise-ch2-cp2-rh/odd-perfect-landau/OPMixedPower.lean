import OPMixedFactor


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


/-- If 2h and 2hx are respectively strictly and weakly below k,
    the h-th power of the entire reading is strictly below r^k. -/
theorem op_mixed_power {A B W : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r)
    (pow : rpow_at Q e o r k A) (rx : rpow_at Q e o r x B)
    (hg : rc_count Q e o g) (gr : Within Q e o g r) (gb : am_mul Q e o g B b)
    (hh : rc_count Q e o h) (dh : IntrinsicSum Q h h m) (mk : Smaller Q e o m k)
    (mx : am_mul Q e o m x y) (yk : Within Q e o y k)
    (bw : rpow_at Q e o b h W) : Smaller Q e o W A := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hm := count_add w hh hh dh
  have hB := op_period_power_count w hr.1 rx
  have hb := count_mul w hg hB gb
  obtain ⟨i,xe⟩ := plus x e
  have hi := rc_succ (rpow_count rx) xe
  obtain ⟨j,hj,ih⟩ := cd_mul w hi hh
  obtain ⟨s,_,im⟩ := cd_mul w hi hm
  have jj := ag_distrib w dh ih ih im
  have ym := ad_right w (an_group w) xe (aq_comm w mx (cd_axis w (rpow_count rx))) am_one_left im
  have jk : Smaller Q e o j k := by
    apply (op_bound w (rpow_count pow) hj).resolve_left
    intro kj
    obtain ⟨u,kk⟩ := plus k k
    obtain ⟨v,yk'⟩ := plus y k
    have vs := within_trans w (op_limit_add w yk
      (show Within Q e o k k from ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩)
      yk' kk) (op_limit_add w kj kj kk jj)
    exact read_no_back w mk ((op_shift w yk' ym).mp vs)
  obtain ⟨c,hc,rb⟩ := cd_mul w hr.1 hB
  obtain ⟨v,_,ch,_⟩ := rpow_total w (cd_axis w hc) hh
  have vc := op_iterated_power w (rpow_succ rx xe rb) ch ih
  have bc := op_within_mul w hB gr (aq_comm w gb (cd_axis w hB)) (aq_comm w rb (cd_axis w hB))
  obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have er : Smaller Q e o e r := ⟨l,hl,fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le))),an_swap w le⟩
  exact op_limit_strict w (op_period_power_count w hb bw) (op_period_power_count w hr.1 pow)
    (op_pow_base w hb bw ch bc) (op_pow_rise w hr.1 er vc pow jk)

#print axioms op_mixed_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
