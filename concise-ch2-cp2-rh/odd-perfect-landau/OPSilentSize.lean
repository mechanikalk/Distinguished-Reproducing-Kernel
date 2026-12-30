import OPTrailJoin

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

/-- At s = 2x+1 and n = ks the three copies of kx cover n.
    Raising the comparison at hk to s then supplies the other hn
    factors of two in the cube. -/
theorem op_silent_size (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hk : rc_count Q e o k) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (kx : am_mul Q e o k x i) (xx : IntrinsicSum Q x x j) (je : IntrinsicSum Q j e s)
    (ks : am_mul Q e o k s n) (cube : rpow_at Q e o x t l)
    (hh : rc_count Q e o h) (hu : am_mul Q e o h k u)
    (low : rpow_at Q e o d u p) (pl : Within Q e o p l)
    (first : rpow_at Q e o x s a) (second : rpow_at Q e o d i b)
    (ab : am_mul Q e o a b c) (_hy : rc_count Q e o y) (cy : Within Q e o c y)
    (he : IntrinsicSum Q h e v) (vn : am_mul Q e o v n z)
    (high : rpow_at Q e o d z g) (last : rpow_at Q e o y t m) : Within Q e o g m := by
  have hd := rc_succ (count_one w) two
  have ht := rpow_count cube
  have hs := rpow_count first
  have hi := rpow_count second
  have hn := count_mul w hk hs ks
  obtain ⟨q,hq,qe⟩ := (rc_cases hx).resolve_left nx
  have ki := op_within_mul w hk ⟨q,hq,an_swap w qe⟩ (am_one_right w (cd_axis w hk)) kx
  obtain ⟨j',_,kj⟩ := cd_mul w hk (count_add w hx hx xx)
  have di := (ri_double w two).mpr (ag_distrib w xx kx kx kj)
  obtain ⟨r,_,it⟩ := cd_mul w hi ht
  have nr := (op_shift w (ag_distrib w je kj (am_one_right w (cd_axis w hk)) ks)
    (ag_distrib w three (aq_comm w di (cd_axis w hi)) (am_one_right w (cd_axis w hi)) it)).mpr ki
  obtain ⟨b',_,bt,_⟩ := rpow_total w (rpow_axis w second) ht
  have dr := op_iterated_power w second bt it
  obtain ⟨n',_,dn,_⟩ := rpow_total w (cd_axis w hd) hn
  obtain ⟨f',hf,nf⟩ := nr
  obtain ⟨d',_,df,_⟩ := rpow_total w (cd_axis w hd) hf
  have hd' := op_period_power_count w hd dn
  have nb := divisor_within w hd' (op_pow_live w (roc_live w (count_one w) two) dr)
    ⟨d',op_period_power_count w hd df,(rpow_add_iff w dn df nf).mp dr⟩
  obtain ⟨p',_,ps,_⟩ := rpow_total w (rpow_axis w low) hs
  obtain ⟨a',_,at',_⟩ := rpow_total w (rpow_axis w first) ht
  obtain ⟨l',_,ls,_⟩ := rpow_total w (rpow_axis w cube) hs
  obtain ⟨s',_,st⟩ := cd_mul w hs ht
  have la := rpow_congr w (op_iterated_power w cube ls (aq_comm w st (cd_axis w ht)))
    (op_iterated_power w first at' st) am_refl am_refl
  have pa := op_pow_base w (op_period_power_count w hd low) ps
    (rpow_move w ls am_refl am_refl la) pl
  obtain ⟨h',_,hn'⟩ := cd_mul w hh hn
  have dp := op_iterated_power w low ps (am_compose w hu ks hn')
  have pn := (rpow_add_iff w dp dn (ad_right w (an_group w) he hn' am_one_left vn)).mp high
  have ha := op_period_power_count w hx first
  have ha' := op_period_power_count w ha at'
  obtain ⟨v',_,an'⟩ := cd_mul w ha' hd'
  obtain ⟨c',_,ab'⟩ := cd_mul w ha' (op_period_power_count w hd dr)
  have gv := op_within_mul w hd' pa (aq_comm w pn (cd_axis w hd')) (aq_comm w an' (cd_axis w hd'))
  have gc := within_trans w gv (op_within_mul w ha' nb an' ab')
  exact within_trans w gc (op_pow_base w (count_mul w ha (op_period_power_count w hd second) ab)
    ((rpow_product w ab at' bt).mpr ab') last cy)

#print axioms op_silent_size
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
