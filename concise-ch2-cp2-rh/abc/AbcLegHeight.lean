import AbcNewFactors
import AbcSquareDescent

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

/-- With the repeated two removed, compare r(a+c) with (2r)c. -/
theorem abc_leg_scale (w : rw_marked Q e o f M D P)
    (point : AbcPoint Q e o a b c n r)
    (two : IntrinsicSum Q e e d) (plus : IntrinsicSum Q a c l)
    (rl : am_mul Q e o r l u) (dr : am_mul Q e o d r j)
    (jc : am_mul Q e o j c h) : Within Q e o u h := by
  obtain ⟨hc,_,_,_,hr,_⟩ := abc_positive w point
  have hd := rc_succ (count_one w) two
  obtain ⟨g,hg,dc⟩ := cd_mul w hd hc
  have bl := az_rotate w (an_swap w point.2.2.2.2.2.1) plus ((ri_double w two).mp dc)
  have rg := aq_comm w (am_compose w (aq_comm w dc (cd_axis w hc)) dr
    (aq_comm w jc (cd_axis w hc))) (cd_axis w hr)
  exact abc_mul_mono w hr hg (abc_within_self w r) ⟨b,point.2.1,an_swap w bl⟩ rl rg

/-- Split the two new radical factors before descending. The common
    scale on the original radical is two, independently of the input. -/
theorem abc_leg_descent (w : rw_marked Q e o f M D P)
    {L J T U A B : X}
    (point : AbcPoint Q e o a b c n r)
    (two : IntrinsicSum Q e e d) (odd : ¬ CountDvd Q e o d b)
    (lift : AbcRightLift Q e o d a b c n r i j k m s)
    (ph : IntrinsicSum Q p e L) (lp : IntrinsicSum Q L p J)
    (ju : IntrinsicSum Q J e U) (uj : IntrinsicSum Q U J T)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (fl : rpow_at Q e o d L A) (ha' : am_mul Q e o h A B)
    (bound : AbcEstimate Q e o k s T h) : AbcEstimate Q e o c r p B := by
  obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
  obtain ⟨l,x,y,z,u,v,t,R,S,H,q,g,al,bl,ac,dt,aa,cc,uv,legs,out,_,rl,_⟩ := lift
  have factors := abc_new_factors w point two odd al bl ac dt out legs
  obtain ⟨_,_,hz,_,_,zz⟩ := legs
  obtain ⟨_,_,_,_,hs,_⟩ := abc_positive w out
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have hl := count_add w point.1 hc al
  have nl := abc_add_live w point.1 hc point.2.2.1 al
  have hR := count_mul w hr hl rl
  have nR := aq_live w rl nr nl
  have hu := count_mul w point.1 point.1 aa
  have hv := count_mul w hc hc cc
  have nz := abc_add_live w hv hu (aq_live w cc nc nc) (an_swap w uv)
  obtain ⟨E,_,Rz⟩ := cd_mul w hR hz
  have se := abc_new_divisor w hr hl hz factors rl Rz
  have first := abc_square_descent w hz nz hR nR hh nh hs zz Rz
    (divisor_within w hs (aq_live w Rz nR nz) se) ju uj bound
  have lower := abc_estimate_lower w hv hz ⟨u,hu,an_swap w uv⟩ first
  obtain ⟨W,hW,dr⟩ := cd_mul w hd hr
  obtain ⟨N,_,wc⟩ := cd_mul w hW hc
  have upper := abc_leg_scale w point two al rl dr wc
  have second := abc_square_descent w hc nc hW (aq_live w dr nd nr)
    hh nh hR cc wc upper ph lp lower
  exact abc_estimate_scale w hd hr hh ph dr fl ha' second

#print axioms abc_leg_scale
#print axioms abc_leg_descent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
