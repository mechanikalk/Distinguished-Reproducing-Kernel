import OPGapExcluded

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

/-- Multiplying the parameter by one plus the original norm
    retains that norm as a divisor without disturbing the form 6L². -/
theorem op_gap_multiple (w : rw_marked Q e o f M D P)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ l a y b n, rc_count Q e o l ∧ (¬ SameRow Q l o) ∧ CountDvd Q e o k l ∧
      am_mul Q e o l l a ∧ am_mul Q e o i a y ∧ rc_count Q e o y ∧
      (¬ SameRow Q y o) ∧ am_mul Q e o y y b ∧ IntrinsicSum Q b e n ∧ ¬ CountCover Q e o n := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  have one := count_one w
  obtain ⟨j,hj,kk⟩ := cd_mul w hk hk
  obtain ⟨x,hx,ix⟩ := cd_mul w hi hj
  have nx := aq_live w ix ni (aq_live w kk nk nk)
  obtain ⟨c,hc,xx⟩ := cd_mul w hx hx
  obtain ⟨p,ce⟩ := plus c e
  have hp := rc_succ hc ce
  have np := roc_live w hc ce
  have pe : ¬ SameRow Q p e := fun eq => aq_live w xx nx nx
    (rc_injective w ce (law.reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  obtain ⟨q,pq⟩ := plus p e
  have hq := rc_succ hp pq
  obtain ⟨l,hl,qk⟩ := cd_mul w hq hk
  have nl := aq_live w qk (roc_live w hp pq) nk
  obtain ⟨a,ha,ll⟩ := cd_mul w hl hl
  obtain ⟨y,hy,ia⟩ := cd_mul w hi ha
  have ny := aq_live w ia ni (aq_live w ll nl nl)
  obtain ⟨b,_,yy⟩ := cd_mul w hy hy
  obtain ⟨n,be⟩ := plus b e
  have eq := residue_add_multiple w one hp np one (am_one_right w (cd_axis w hp)) (an_swap w pq)
  have kl := residue_mul_right w hp np eq hk am_one_left qk
  have ja := residue_mul w hp np kl kl kk ll
  have xy := residue_mul w hp np (residue_refl w hi hp np) ja ix ia
  have pn := residue_add_right w hp np (residue_mul w hp np xy xy xx yy) one ce be
  have div := residue_dvd_transport w hp pn (cd_self w hp)
  refine ⟨l,a,y,b,n,hl,nl,⟨q,hq,aq_comm w qk (cd_axis w hk)⟩,ll,ia,hy,ny,yy,be,?_⟩
  intro cover
  have hn := rc_succ (count_mul w hy hy yy) be
  rcases cover.2.2 p hp ((count_image_order w hn).mp div) with back|top
  · have ps := cd_antisymm w div (back (cd_self w hp))
    have cb := rc_injective w ce be ps
    have klt := op_growth_three_scale w hk nk (show Smaller Q e o e q from
      ⟨p,hp,np,an_swap w pq⟩) (am_one_right w (cd_axis w hk)) (aq_comm w qk (cd_axis w hk))
    have sq (u v r s : X) (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
        (hv : rc_count Q e o v) (small : Smaller Q e o u v)
        (uu : am_mul Q e o u u r) (vv : am_mul Q e o v v s) : Smaller Q e o r s := by
      obtain ⟨z,_,uz⟩ := cd_mul w hu hv
      have rz := op_growth_three_scale w hu nu small uu uz
      obtain ⟨g,hg,_,ug⟩ := small
      have zs := op_within_mul w hv ⟨g,hg,ug⟩ (aq_comm w uz (cd_axis w hv)) vv
      exact (op_bound w (count_mul w hv hv vv) (count_mul w hu hu uu)).resolve_left
        (fun sr => read_no_back w rz (within_trans w zs sr))
    have small := op_growth_three_scale w hi ni (sq k l j a hk nk hl klt kk ll) ix ia
    exact read_no_back w (sq x y c b hx nx hy small xx yy)
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev cb)⟩
  exact pe ((count_image_top w hp).mp top)

#print axioms op_gap_multiple
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
