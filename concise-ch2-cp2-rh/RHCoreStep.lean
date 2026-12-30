import RHChannelIdentity

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f t n m y u v r l d : X} {A B : X × X}

/-- On a singleton, the second coordinate and the zeroth power are
    both the unit, so the core is the first coordinate. -/
theorem core_base (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rt : Aligned Q e t) (rn : Aligned Q e n)
    (step : Channel Q e o t n (e,o) A)
    (first : ∃ x, IntrinsicSum Q A.1 e x ∧ IntrinsicSum Q u A.2 x) : u = A.1 := by
  have ra := channel_axis w rt rn (a := (e,o)) ⟨am_unit,am_null w⟩ step
  obtain ⟨_,_,_,_,nh,ph⟩ := step
  obtain ⟨_,pe,uh⟩ := first
  have group := an_group w
  have zero := group.reversible.toProbeSum.zero (ra_origin w)
  have no := am_congr w nh (am_zero_right w rn) am_refl am_refl
  have he : SameRow Q A.2 e := group.single ((ag_rows w am_refl no am_refl).mp ph) (zero e).2
  exact pin (rw_exact pin ra.1)
    (group.cancel (an_swap w ((ag_rows w am_refl he am_refl).mp uh)) (an_swap w pe) am_refl)

/-- For any nonempty prefix with core u and previous power v, the next
    core r satisfies (r + n*v) + m = (t+n)*u. This also covers t = 0. -/
theorem core_step (w : rw_marked Q e o f M D P)
    (rt : Aligned Q e t) (rn : Aligned Q e n)
    (step : Channel Q e o t n A B) (th : am_mul Q e o t A.2 y)
    (hp : IntrinsicSum Q m y A.1)
    (first : ∃ x, IntrinsicSum Q A.1 v x ∧ IntrinsicSum Q u A.2 x)
    (last : ∃ x, IntrinsicSum Q B.1 l x ∧ IntrinsicSum Q r B.2 x)
    (tv : am_mul Q e o t v l) (nv : am_mul Q e o n v d) :
    ∃ a b, IntrinsicSum Q t n a ∧ am_mul Q e o a u b ∧
      ∃ c, IntrinsicSum Q r d c ∧ IntrinsicSum Q c m b := by
  obtain ⟨a,_,tn,ap,nh,ph⟩ := step
  obtain ⟨x,pv,uh⟩ := first
  obtain ⟨_,pl,rh⟩ := last
  have ra := an_sum_axis w rt rn tn
  have group := an_group w
  obtain ⟨b,au,_⟩ := am_total w ra u
  obtain ⟨_,ah,_⟩ := am_total w ra A.2
  obtain ⟨_,av,_⟩ := am_total w ra v
  obtain ⟨_,ax,_⟩ := am_total w ra x
  -- The new second coordinate is m + (t+n)*H.
  have mh := az_rotate w hp (ad_right w group tn th nh ah) ph
  -- Multiply U + H = P + V by t+n and group P' with t*V.
  have ld := ad_right w group tn tv nv av
  have lhs := ag_distrib w pv ap av ax
  have yd := an_swap w (az_rotate w (an_swap w ld) (an_swap w pl) (an_swap w lhs))
  obtain ⟨c,rd⟩ := group.reversible.toProbeSum.total r d
  have hc := az_rotate w (an_swap w rh) rd yd
  exact ⟨a,b,tn,au,c,rd,az_difference w hc (an_swap w (ag_distrib w uh au ah ax))
    (an_swap w mh)⟩

#print axioms core_base
#print axioms core_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
