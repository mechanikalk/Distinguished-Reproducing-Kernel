import OPCloseFive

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


/-- At x = p+r the quotient L of the norm is x+(r+k), where
    pk is the norm at r. The new gap s = r+k has norm Lk. -/
theorem op_close_step {L : X} (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hr : rc_count Q e o r) (pr : IntrinsicSum Q p r x)
    (hk : rc_count Q e o k) (rr : am_mul Q e o r r c) (ce : IntrinsicSum Q c e n)
    (pk : am_mul Q e o p k n) (xx : am_mul Q e o x x a)
    (ae : IntrinsicSum Q a e b) (pl : am_mul Q e o p L b)
    (rs : IntrinsicSum Q r k s) :
    IntrinsicSum Q x s L ∧ ∃ i j, am_mul Q e o s s i ∧ IntrinsicSum Q i e j ∧
      am_mul Q e o L k j := by
  have law := an_group w
  have hx := count_add w hp.1 hr pr
  have hs := count_add w hr hk rs
  obtain ⟨u,_,px⟩ := cd_mul w hp.1 hx
  obtain ⟨v,_,rx⟩ := cd_mul w hr hx
  obtain ⟨z,_,pz⟩ := cd_mul w hp.1 hr
  obtain ⟨t,_,ps⟩ := cd_mul w hp.1 hs
  have uv := ad_right w law pr px rx xx
  have zc := ad_right w law pr pz rr (aq_comm w rx (cd_axis w hx))
  have zn := ag_distrib w rs pz pk ps
  have ut := az_rotate w uv (bezout_translate w ce zc zn) ae
  obtain ⟨h,xh⟩ := law.reversible.toProbeSum.total x s
  obtain ⟨q,_,ph⟩ := cd_mul w hp.1 (count_add w hx hs xh)
  have hl := (am_cancel w hp.2.1 ph pl).mpr (law.single (ag_distrib w xh px ps ph) ut)
  have xs := (ag_rows w am_refl am_refl hl).mp xh
  obtain ⟨g,_,rk⟩ := cd_mul w hr hk
  obtain ⟨m,_,rm⟩ := cd_mul w hr hs
  obtain ⟨y,_,xk⟩ := cd_mul w hx hk
  obtain ⟨d,_,sk⟩ := cd_mul w hs hk
  obtain ⟨i,_,ss⟩ := cd_mul w hs hs
  obtain ⟨j,_,lk⟩ := cd_mul w (count_add w hx hs xs) hk
  have cg := ag_distrib w rs rr rk rm
  have ng := ad_right w law pr pk rk xk
  have me := bezout_translate w ce (an_swap w cg) (an_swap w ng)
  have md := ag_distrib w rs (aq_comm w rm (cd_axis w hs)) sk ss
  have yd := ad_right w law xs xk sk lk
  exact ⟨xs,i,j,ss,bezout_translate w me (an_swap w md) (an_swap w yd),lk⟩

#print axioms op_close_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
