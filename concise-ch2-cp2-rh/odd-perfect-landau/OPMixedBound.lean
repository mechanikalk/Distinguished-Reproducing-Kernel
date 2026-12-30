import OPMixedBlock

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

/-- If n covers three copies and u covers two copies of n,
    then u covers five copies of the original count. -/
theorem op_mixed_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (five : IntrinsicSum Q t d l) (ha : rc_count Q e o a)
    (ta : am_mul Q e o t a b) (fa : am_mul Q e o l a c)
    (bn : Within Q e o b n) (nn : IntrinsicSum Q n n y) (yu : Within Q e o y u) :
    Within Q e o c u := by
  have hd := rc_succ (count_one w) two
  obtain ⟨x,_,da⟩ := cd_mul w hd ha
  obtain ⟨z,bb⟩ := (an_group w).reversible.toProbeSum.total b b
  have xb : Within Q e o x b := ⟨a,ha,ad_right w (an_group w) three da am_one_left ta⟩
  have cz := (op_shift w (ad_right w (an_group w) five ta da fa) bb).mpr xb
  exact within_trans w cz (within_trans w (op_within_mul w hd bn
    ((ri_double w two).mpr bb) ((ri_double w two).mpr nn)) yu)

/-- The return at p+1 puts r in j+1. Odd j excludes j+1=r,
    so two copies of the predecessor of r fit into j. -/
theorem op_mixed_back (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (ha : rc_count Q e o a)
    (hb : rc_count Q e o b) (hj : rc_count Q e o j) (hp : CountPrime Q e o p)
    (pj : am_mul Q e o p j b) (pe : IntrinsicSum Q p e q)
    (rq : CountDvd Q e o r q) (le : IntrinsicSum Q l e r)
    (lb : am_mul Q e o l b x) (ra : am_mul Q e o r a y)
    (xe : IntrinsicSum Q x e y) (dl : CountDvd Q e o d l)
    (oj : ¬ CountDvd Q e o d j) (ll : IntrinsicSum Q l l n) : Within Q e o n j := by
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
  exact within_trans w ⟨e,count_one w,(rc_add_step w le ll).mp (an_swap w rl)⟩ mj

theorem op_mixed_pred (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r)
    (dl : CountDvd Q e o d l) : Smaller Q e o e l := by
  have nl : ¬ SameRow Q l o := fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  obtain ⟨s,hs,se⟩ := (rc_cases hl).resolve_left nl
  refine ⟨s,hs,?_,an_swap w se⟩
  intro so
  obtain ⟨i,hi,di⟩ := cd_move w dl am_refl (am_rev ((rc_add_zero w so).mp (an_swap w se)))
  exact am_one_live w (rc_injective w two ((an_group w).reversible.toProbeSum.zero
    (ra_origin w) e).1 (factor_one w (rc_succ (count_one w) two) hi di).1)

#print axioms op_mixed_bound
#print axioms op_mixed_back
#print axioms op_mixed_pred
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
