import OPPrescribe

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

/-- For two even inputs with midpoint y and half gap h, the second
    norm exceeds the first by four times h*y. Every divisor of the
    first norm is odd, so both doublings cancel in the return test. -/
theorem op_gap_product (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hx : rc_count Q e o x) (dx : CountDvd Q e o d x)
    (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e b)
    (hh : rc_count Q e o h) (xh : IntrinsicSum Q x h y) (yh : IntrinsicSum Q y h z)
    (ht : am_mul Q e o h y t) (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e s)
    (hg : rc_count Q e o g) (gb : CountDvd Q e o g b) :
    CountDvd Q e o g s ↔ CountDvd Q e o g t := by
  have hd := rc_succ (count_one w) two
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have pd : CountPrime Q e o d :=
    ⟨hd,roc_live w (count_one w) two,fun de => am_one_live w (rc_injective w two (zero e).1 de),
      fun _ _ hr hs => factor_two w hr hs two⟩
  have odd : ¬ CountDvd Q e o d g := by
    intro dg
    obtain ⟨r,hr,dr⟩ := cd_diff w hd (count_one w) (cd_trans w dx ⟨x,hx,xx⟩)
      (cd_trans w dg gb) ae
    exact pd.2.2.1 (factor_one w hd hr dr).1
  have hy := count_add w hx hh xh
  have hz := count_add w hy hh yh
  have ct := count_mul w hh hy ht
  obtain ⟨k,hk,dh⟩ := cd_mul w hd hh
  obtain ⟨l,hl,dy⟩ := cd_mul w hd hy
  have xk := az_rotate w xh (ad_right w (an_group w) two am_one_left am_one_left dh) yh
  have xz := az_rotate w xh (an_swap w yh)
    (ad_right w (an_group w) two am_one_left am_one_left dy)
  obtain ⟨m,_,dd⟩ := cd_mul w hd hd
  obtain ⟨u,hu,dt⟩ := cd_mul w hd ct
  obtain ⟨v,hv,du⟩ := cd_mul w hd hu
  have kl := aq_quad w dd ht dh dy (am_compose w dd dt du)
  obtain ⟨i,_,xi⟩ := cd_mul w hx hz
  obtain ⟨j,_,xj⟩ := cd_mul w hx hk
  obtain ⟨n,_,zn⟩ := cd_mul w hz hk
  have aj := ag_distrib w xk xx xj xi
  have in' := ag_distrib w xk (aq_comm w xi (cd_axis w hz)) zn zz
  have jn := ad_right w (an_group w) xz xj zn (aq_comm w kl (cd_axis w hl))
  have bv := bezout_translate w (az_rotate w aj jn in') (an_swap w ae) (an_swap w ce)
  constructor
  · intro gs
    exact op_peel w pd ct dt hg odd (op_peel w pd hu du hg odd (cd_diff w hg hv gb gs bv))
  intro gt
  have gu := cd_add w gt gt (ad_right w (an_group w) two am_one_left am_one_left dt)
  have gv := cd_add w gu gu (ad_right w (an_group w) two am_one_left am_one_left du)
  exact cd_add w gb gv bv

#print axioms op_gap_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
