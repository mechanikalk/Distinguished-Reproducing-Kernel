import OPQuadFree

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f f' a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The gap beyond 2r−1 in j is another multiple of r.
    If equal to r it would make j even. Thus any positive gap
    contains two copies of r, leaving at least 4(r−1) in j. -/
theorem op_quad_back {L : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e L)
    (hl : rc_count Q e o l) (hr : CountPrime Q e o r) (ha : rc_count Q e o a)
    (hb : rc_count Q e o b) (hj : rc_count Q e o j) (hp : CountPrime Q e o p)
    (pj : am_mul Q e o p j b) (pe : IntrinsicSum Q p e q)
    (rq : CountDvd Q e o r q) (le : IntrinsicSum Q l e r)
    (lb : am_mul Q e o l b x) (ra : am_mul Q e o r a y)
    (xe : IntrinsicSum Q x e y) (dl : CountDvd Q e o d l)
    (oj : ¬ CountDvd Q e o d j) (ll : am_mul Q e o L l n) :
    Within Q e o n j ∨ IntrinsicSum Q l r j := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨u,_,qj⟩ := cd_mul w (rc_succ hp.1 pe) hj
  obtain ⟨c,_,rb⟩ := cd_mul w hr.1 hb
  obtain ⟨z,je⟩ := plus j e
  obtain ⟨v,yu⟩ := plus y u
  have bj := ad_right w law pe pj am_one_left qj
  have xb := ad_right w law le lb am_one_left rb
  have rv := cd_add w (show CountDvd Q e o r y from ⟨a,ha,ra⟩) (cd_trans w rq ⟨j,hj,qj⟩) yu
  have cz := raq_medial w xe bj xb (an_swap w je) yu
  have rz := cd_diff w hr.1 (rc_succ hj je) ⟨b,hb,rb⟩ rv cz
  have diff : ¬ SameRow Q z r := fun zr =>
    oj (cd_move w dl am_refl (rc_injective w le je (am_rev zr)))
  obtain ⟨m,rl⟩ := plus r l
  obtain ⟨g,rr⟩ := plus r r
  have mg := (rc_add_step w le rl).mp rr
  have mz := op_twice w hr.1 (roc_live w hj je) rz diff rr
  have mj := (op_shift w (an_swap w mg) (an_swap w je)).mp mz
  obtain ⟨k,hk,mk⟩ := mj
  rcases hs_row_cases w k o with ko|nk
  · exact .inr ((ag_rows w am_refl am_refl ((rc_add_zero w ko).mp mk)).mp (an_swap w rl))
  have gk := bezout_translate w mk (an_swap w mg) (an_swap w je)
  have rk := cd_diff w hr.1 hk (cd_add w (cd_self w hr.1) (cd_self w hr.1) rr) rz gk
  have miss : ¬ SameRow Q k r := by
    intro kr
    have lg := az_rotate w (an_swap w rl) rr ((ag_rows w am_refl kr am_refl).mp mk)
    exact oj (cd_add w dl ⟨r,hr.1,(ri_double w two).mpr rr⟩ lg)
  have gk' := op_twice w hr.1 nk rk miss rr
  obtain ⟨s,_,ds⟩ := cd_mul w (rc_succ (count_one w) two) hl
  have sm : Within Q e o s m := ⟨e,count_one w,
    (rc_add_step w le ((ri_double w two).mp ds)).mp (an_swap w rl)⟩
  have lr : Within Q e o l r := ⟨e,count_one w,le⟩
  have sg := op_limit_add w lr lr ((ri_double w two).mp ds) rr
  exact .inl (op_limit_add w sm (within_trans w sg gk')
    (ad_right w law (az_rotate w three two four) ds ds ll) mk)

#print axioms op_quad_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
