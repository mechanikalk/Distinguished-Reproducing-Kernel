import AbcSmoothBoth
import AbcSmoothStep
import AbcSmoothTarget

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

/-- A listing of the first U labels, in both summand orders, fits
    inside s only if the rounded multiple s is at most twice (k+1)r. -/
theorem abc_smooth_fill (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r) (different : ¬ SameRow Q a b)
    (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l) (ck : rpow_at Q e o c k x)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (rs : CountDvd Q e o r s)
    (hp : rc_count Q e o p) (pr : IntrinsicSum Q p r s)
    (pl : rpow_at Q e o p l u) (sl : rpow_at Q e o s l z)
    (ux : Smaller Q e o u x) (xz : Within Q e o x z)
    (lr : am_mul Q e o l r t) (tt : IntrinsicSum Q t t h)
    (cap : AbcAtMost Q e o s (AbcSmoothEntry Q e o s k l)) : Within Q e o s h := by
  obtain ⟨hc,_,_,_,hr,_,_⟩ := abc_positive w point
  have ht := count_mul w (rc_succ hk kl) hr lr
  refine (abc_order w hs (count_add w ht ht tt)).resolve_right ?_
  rintro ⟨g,hg,ng,hg'⟩
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨U,tg⟩ := plus t g
  have hU := count_add w ht hg tg
  have tU := az_rotate w tt tg hg'
  obtain ⟨W,UU⟩ := plus U U
  have sw : Smaller Q e o s W := ⟨g,hg,ng,an_swap w (az_rotate w (an_swap w tg) tU UU)⟩
  obtain ⟨sa,sb,sc⟩ := (abc_smooth_support w point hs).mp rs
  obtain ⟨y,sk,hy,_⟩ := abc_power w hs ns hk
  obtain ⟨v,_,Uy⟩ := cd_mul w hU hy
  have vu := abc_smooth_step w hs hp hr pr hk kl hU lr (an_swap w tU) sk pl Uy
  refine read_no_back w sw (abc_smooth_both w different hU UU cap ?_)
  intro j hj nj jU
  obtain ⟨m,hm,jy⟩ := cd_mul w hj hy
  have mv := abc_mul_mono w hj hy jU (abc_within_self w y) jy Uy
  exact ⟨sa,sb,point.2.2.2.2.1,hj,nj,c,x,y,z,m,point.2.2.2.2.2.1,sc,ck,sk,sl,jy,
    abc_smooth_above w hm (abc_power_count w hc ck) (within_trans w mv vu) ux,xz⟩

#print axioms abc_smooth_fill
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
