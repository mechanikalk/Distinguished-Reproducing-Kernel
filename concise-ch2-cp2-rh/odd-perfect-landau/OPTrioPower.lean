import OPTrioSmall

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

/-- If r occurs once in the odd sum m of two inputs, their norms
    cannot both contain r². The square gap gives m²+N(x)=2mx+N(z),
    so a second copy in both norms would force r into 2x. -/
theorem op_trio_power (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hr : CountPrime Q e o r) (rr : am_mul Q e o r r u)
    (om : ¬ CountDvd Q e o d m) (rm : CountDvd Q e o r m)
    (miss : ¬ CountDvd Q e o u m) (hx : rc_count Q e o x) (hz : rc_count Q e o z)
    (xz : IntrinsicSum Q x z m) (xx : am_mul Q e o x x a) (ae : IntrinsicSum Q a e n)
    (zz : am_mul Q e o z z c) (ce : IntrinsicSum Q c e s)
    (un : CountDvd Q e o u n) (us : CountDvd Q e o u s) : False := by
  have hd := rc_succ (count_one w) two
  have hu := count_mul w hr.1 hr.1 rr
  have hm := count_add w hx hz xz
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,_,mm⟩ := cd_mul w hm hm
  obtain ⟨y,hy,xm⟩ := cd_mul w hx hm
  obtain ⟨j,hj,dy⟩ := cd_mul w hd hy
  obtain ⟨g,ai⟩ := plus a i
  have jc := op_grid_square_gap w hx hm hz xz zz xx mm xm ((ri_double w two).mp dy) ai
  obtain ⟨v,ge⟩ := plus g e
  have ui := op_pair_dvd w hr.1 hm rm rm rr mm
  have uv := cd_add w ui un (az_rotate w (an_swap w ai) ae ge)
  have uj := cd_diff w hu hj us uv (an_swap w (az_rotate w jc ce ge))
  obtain ⟨h,hh,rh⟩ := id rm
  obtain ⟨k,hk,dx⟩ := cd_mul w hd hx
  obtain ⟨b,_,hk'⟩ := cd_mul w hh hk
  have mk := aq_comm w (am_compose w dx xm dy) (cd_axis w hm)
  have rb := op_unscale w hr.2.1 hr.1 rr (op_reassociate w rh hk' mk) uj
  have rk := (count_euclid w hr hh hk hk' rb).resolve_left fun hit =>
    miss (op_pair_dvd w hr.1 hh (cd_self w hr.1) hit rr rh)
  rcases count_euclid w hr hd hx dx rk with ⟨q,hq,rq⟩|rx
  · have qe := (factor_two w hr.1 hq two rq).resolve_left hr.2.2.1
    have dr := am_congr w rq (am_one_right w (cd_axis w hr.1)) am_refl qe
    exact om (cd_move w rm (am_rev dr) am_refl)
  have rn := cd_trans w (show CountDvd Q e o r u from ⟨r,hr.1,rr⟩) un
  obtain ⟨t,ht,rt⟩ := cd_diff w hr.1 (count_one w) (cd_trans w rx ⟨x,hx,xx⟩) rn ae
  exact hr.2.2.1 (factor_one w hr.1 ht rt).1

#print axioms op_trio_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
