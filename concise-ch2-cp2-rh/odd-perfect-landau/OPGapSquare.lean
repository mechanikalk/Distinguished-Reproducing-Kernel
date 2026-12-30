import OPGapTen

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

/-- If r ≤ u + g then ur ≤ u² + gr. For r ≤ u the first term
    suffices. Otherwise expand u(u + g) and use gu ≤ gr.
    A second copy of gr bounds r² by 2g(m + r). -/
theorem op_gap_square (w : rw_marked Q e o f M D P) (hg : rc_count Q e o g)
    (ten : IntrinsicSum Q g g k) (hm : rc_count Q e o m) (hu : rc_count Q e o u)
    (hr : rc_count Q e o r) (uu : am_mul Q e o u u h) (gm : am_mul Q e o k m i)
    (hi : Within Q e o h i) (ug : IntrinsicSum Q u g v) (rv : Within Q e o r v)
    (rr : am_mul Q e o r r a) (mr : IntrinsicSum Q m r j) (kj : am_mul Q e o k j b) :
    Within Q e o a b := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have hv := count_add w hu hg ug
  obtain ⟨l,_,gl⟩ := cd_mul w hg hm
  obtain ⟨n,_,gj⟩ := cd_mul w hg (count_add w hm hr mr)
  obtain ⟨s,hs,gr⟩ := cd_mul w hg hr
  have ll := ad_right w law ten gl gl gm
  have nn := ad_right w law ten gj gj kj
  have ls := ag_distrib w mr gl gr gj
  obtain ⟨t,ln⟩ := plus l n
  have is' := bezout_translate w ls ll ln
  have ts := bezout_translate w ls (an_swap w ln) nn
  obtain ⟨y,_,ur⟩ := cd_mul w hu hr
  have yt : Within Q e o y t := by
    rcases op_bound w hr hu with ru|⟨d,hd,_,ud⟩
    · exact within_trans w (op_within_mul w hu ru ur uu) (within_trans w hi ⟨s,hs,is'⟩)
    obtain ⟨c,_,gu⟩ := cd_mul w hg hu
    obtain ⟨p,_,uv⟩ := cd_mul w hu hv
    have hc := ad_right w law ug uu gu (aq_comm w uv (cd_axis w hv))
    obtain ⟨q,hq⟩ := plus h s
    have pq := (op_shift w hc hq).mpr (op_within_mul w hg ⟨d,hd,ud⟩ gu gr)
    have qt := (op_shift w (an_swap w hq) (an_swap w is')).mpr hi
    exact within_trans w (op_within_mul w hu rv ur uv) (within_trans w pq qt)
  obtain ⟨x,_,vr⟩ := cd_mul w hv hr
  have ys := ad_right w law ug ur gr vr
  exact within_trans w (op_within_mul w hr rv rr (aq_comm w vr (cd_axis w hr)))
    ((op_shift w (an_swap w ys) (an_swap w ts)).mpr yt)

#print axioms op_gap_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
