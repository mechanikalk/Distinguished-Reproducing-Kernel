import OPWideMotion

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

/-- Since r divides j+1 and j is odd, either j is twice
    r minus one or three predecessors of r fit in j. -/
theorem op_seven_back (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hl : rc_count Q e o l) (hr : CountPrime Q e o r) (ha : rc_count Q e o a)
    (hb : rc_count Q e o b) (hj : rc_count Q e o j) (hp : CountPrime Q e o p)
    (pj : am_mul Q e o p j b) (pe : IntrinsicSum Q p e q)
    (rq : CountDvd Q e o r q) (le : IntrinsicSum Q l e r)
    (lb : am_mul Q e o l b x) (ra : am_mul Q e o r a y)
    (xe : IntrinsicSum Q x e y) (dl : CountDvd Q e o d l)
    (oj : ¬ CountDvd Q e o d j) (tl : am_mul Q e o t l n) :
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
  have lk := within_trans w ⟨e,count_one w,le⟩ (divisor_within w hr.1 nk rk)
  obtain ⟨s,_,ds⟩ := cd_mul w (rc_succ (count_one w) two) hl
  have sl := ad_right w law three ds am_one_left tl
  have sm : Within Q e o s m := ⟨e,count_one w,
    (rc_add_step w le ((ri_double w two).mp ds)).mp (an_swap w rl)⟩
  obtain ⟨a',ml⟩ := plus m l
  exact .inl (within_trans w ((op_shift w (an_swap w sl) (an_swap w ml)).mpr sm)
    ((op_shift w ml mk).mpr lk))

#print axioms op_seven_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
