import AbcSmooth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a k l p r s t u v y : X}

/-- For p + r = s and a + (k+1)r = s, the upper power splits
    into a s^k and the very same term (k+1)r s^k that bounds
    the gap between the powers. Cancel it to get a s^k ≤ p^(k+1). -/
theorem abc_smooth_step (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (hp : rc_count Q e o p) (hr : rc_count Q e o r)
    (pr : IntrinsicSum Q p r s) (hk : rc_count Q e o k) (kl : IntrinsicSum Q k e l)
    (ha : rc_count Q e o a) (lr : am_mul Q e o l r t) (atS : IntrinsicSum Q a t s)
    (sk : rpow_at Q e o s k y) (pl : rpow_at Q e o p l u)
    (ay : am_mul Q e o a y v) : Within Q e o v u := by
  have group := an_group w
  have plus := group.reversible.toProbeSum.total
  have hl := rc_succ hk kl
  have ht := count_mul w hl hr lr
  have hy := abc_power_count w hs sk
  have axis := cd_axis w hy
  obtain ⟨z,_,sy⟩ := cd_mul w (count_add w ha ht atS) hy
  obtain ⟨m,_,ly⟩ := cd_mul w hl hy
  obtain ⟨b,_,yt⟩ := cd_mul w hy ht
  have mr := am_compose w (aq_comm w ly axis) lr yt
  have bv := ag_distrib w (an_swap w atS) yt (aq_comm w ay axis) (aq_comm w sy axis)
  obtain ⟨x,ub⟩ := plus u b
  obtain ⟨g,hg,zg⟩ := abc_span_bernoulli w hr hp pr hk kl pl (rpow_succ sk kl sy) sk ly mr ub
  obtain ⟨h,vg⟩ := plus v g
  have hu := group.cancel (az_rotate w bv vg zg) (an_swap w ub) am_refl
  exact ⟨g,hg,(ag_rows w am_refl am_refl hu).mp vg⟩

#print axioms abc_smooth_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
