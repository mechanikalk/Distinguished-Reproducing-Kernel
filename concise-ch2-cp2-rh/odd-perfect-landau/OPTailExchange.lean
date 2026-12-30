import OPTailCases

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

/-- Write H=B+1, D=2B, C=D+1, E=2H. If H·am ≤ B·bu
    and Cb ≤ Ea then Cm ≤ Du. The common cancelled factor
    is Ha, and the last exchange uses BE=DH. -/
theorem op_tail_exchange {B H D' C E : X} (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (be : IntrinsicSum Q B e H)
    (bb : IntrinsicSum Q B B D') (de : IntrinsicSum Q D' e C) (hh : IntrinsicSum Q H H E)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (hb : rc_count Q e o b) (hm : rc_count Q e o m) (hu : rc_count Q e o u)
    (am : am_mul Q e o a m n) (bu : am_mul Q e o b u s)
    (hr : am_mul Q e o H n r) (bs : am_mul Q e o B s t)
    (ru : Within Q e o r t)
    (cb : am_mul Q e o C b x) (ea : am_mul Q e o E a y) (xy : Within Q e o x y)
    (cm : am_mul Q e o C m i) (du : am_mul Q e o D' u j) : Within Q e o i j := by
  have hH := rc_succ hB be
  have hd := count_add w hB hB bb
  have hC := rc_succ hd de
  have hi := count_mul w hC hm cm
  have hj := count_mul w hd hu du
  obtain ⟨v,hv,va⟩ := cd_mul w hH ha
  obtain ⟨l,hl,bl⟩ := cd_mul w hB hu
  have vm := am_compose w va am hr
  have lb := am_compose w bl (aq_comm w bu (cd_axis w hu)) bs
  obtain ⟨X',cr,_⟩ := am_total w (cd_axis w hC) r
  obtain ⟨Y,ct,_⟩ := am_total w (cd_axis w hC) t
  have ix := am_compose w cm (aq_comm w vm (cd_axis w hm)) cr
  have yl := am_compose w cb (aq_comm w lb (cd_axis w hb)) ct
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨g,hg,bE⟩ := cd_mul w hB (count_add w hH hH hh)
  have dh := am_compose w (aq_comm w ((ri_double w two).mpr bb) (cd_axis w hB))
    ((ri_double w two).mpr hh) bE
  obtain ⟨q,hq,ua⟩ := cd_mul w hu ha
  obtain ⟨z,_,gz⟩ := cd_mul w hg hq
  have lz := aq_quad w bE ua bl ea gz
  have jz := aq_quad w dh ua du va gz
  exact op_limit_cancel w hv (aq_live w va (roc_live w hB be) na) hi hj
    (aq_comm w ix (cd_axis w hv)) (aq_comm w jz (cd_axis w hv))
    (within_trans w (op_within_mul w hC ru cr ct)
      (op_within_mul w hl xy (aq_comm w yl (cd_axis w hl)) lz))

#print axioms op_tail_exchange
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
