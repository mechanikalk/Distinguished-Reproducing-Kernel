import OPGapUnbounded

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

/-- For y=k+u+v and H=u²−1, reading the same state from
    the u side gives (k+u)² + H = 2uy. -/
theorem op_gap_balance (w : rw_marked Q e o f M D P)
    (hu : rc_count Q e o u) (_hv : rc_count Q e o v) (hk : rc_count Q e o k)
    (ku : IntrinsicSum Q k u a) (av : IntrinsicSum Q a v y)
    (state : OPGapState Q e o u v k) (uu : am_mul Q e o u u x) (he : IntrinsicSum Q h e x)
    (aa : am_mul Q e o a a b) (uy : am_mul Q e o u y c) (cc : IntrinsicSum Q c c g) :
    IntrinsicSum Q b h g := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨i,j,l,kk,uv,jj,le⟩ := state
  have ha := count_add w hk hu ku
  obtain ⟨r,_,kr⟩ := cd_mul w hk hu
  obtain ⟨s,_,ka⟩ := cd_mul w hk ha
  obtain ⟨t,_,ua⟩ := cd_mul w hu ha
  have ir := ag_distrib w ku kk kr ka
  have rx := ag_distrib w ku (aq_comm w kr (cd_axis w hu)) uu ua
  have st := ad_right w law ku ka ua aa
  have tj := ag_distrib w av ua uv uy
  obtain ⟨p,ih⟩ := plus i h
  have lx := az_rotate w le (an_swap w he) ih
  obtain ⟨q,sh⟩ := plus s h
  have rp := az_rotate w (an_swap w ir) ih sh
  have lt := az_rotate w lx (an_swap w rx) (an_swap w rp)
  obtain ⟨m,tt⟩ := plus t t
  have lm := raq_medial w (an_swap w tj) (an_swap w tj) jj tt cc
  have qt := bezout_translate w tt lt lm
  obtain ⟨z,bh⟩ := plus b h
  have tq := az_rotate w (an_swap w st) sh bh
  exact (ag_rows w am_refl am_refl (law.single tq (an_swap w qt))).mp bh

#print axioms op_gap_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
