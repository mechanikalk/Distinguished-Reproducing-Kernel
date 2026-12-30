import OPColumnSecond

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

/-- Adding v at a and at k changes the two squares by amounts
    differing by uv+uv. Cancelling the shared part gives both
    directions of the test for the unit gap. -/
theorem op_gap_identity (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (hv : rc_count Q e o v) (hk : rc_count Q e o k)
    (ku : IntrinsicSum Q k u a) (kv : IntrinsicSum Q k v b) (av : IntrinsicSum Q a v y)
    (yy : am_mul Q e o y y c) (ce : IntrinsicSum Q c e n)
    (aa : am_mul Q e o a a g) (bb : am_mul Q e o b b h)
    (kk : am_mul Q e o k k i) (uv : am_mul Q e o u v j) (jj : IntrinsicSum Q j j l) :
    IntrinsicSum Q g h n ↔ IntrinsicSum Q l e i := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have ha := count_add w hk hu ku
  have hb := count_add w hk hv kv
  have hy := count_add w ha hv av
  have bu := bezout_translate w ku (an_swap w kv) (an_swap w av)
  obtain ⟨p,_,kp⟩ := cd_mul w hk hv
  obtain ⟨q,_,bq⟩ := cd_mul w hb hv
  obtain ⟨r,_,ar⟩ := cd_mul w ha hv
  obtain ⟨s,_,ys⟩ := cd_mul w hy hv
  obtain ⟨t,_,kt⟩ := cd_mul w hk hb
  obtain ⟨x,_,ax⟩ := cd_mul w ha hy
  obtain ⟨d,pq⟩ := plus p q
  obtain ⟨m,rs⟩ := plus r s
  have di := an_swap w (az_rotate w (ag_distrib w kv kk kp kt) pq
    (ag_distrib w kv (aq_comm w kt (cd_axis w hb)) bq bb))
  have gm := az_rotate w (ag_distrib w av aa ar ax) rs
    (ag_distrib w av (aq_comm w ax (cd_axis w hy)) ys yy)
  have dl := raq_medial w (ad_right w law ku kp uv ar) (ad_right w law bu bq uv ys) pq jj rs
  constructor
  · intro gh
    obtain ⟨z,me⟩ := plus m e
    obtain ⟨f',le⟩ := plus l e
    have zh := law.cancel (az_rotate w gm me ce) gh am_refl
    have eq := law.cancel (az_rotate w dl le me) di zh
    exact (ag_rows w am_refl am_refl eq).mp le
  intro le
  exact az_rotate w gm (bezout_translate w le dl di) ce

#print axioms op_gap_identity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
