import OPScaleFactor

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


/-- A return of r at p+1 fixes j+1 as a multiple rh at least 2r
    and makes the positive gap Lv−i a multiple of A. -/
theorem op_scale_return (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (hp : CountPrime Q e o p) (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v)
    (hi : rc_count Q e o i) (ji : am_mul Q e o j i v)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z) (az : CountDvd Q e o a z)
    (rq : CountDvd Q e o r q) (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r)
    (lb : am_mul Q e o l b x) (ra : am_mul Q e o r a y) (xe : IntrinsicSum Q x e y)
    (je : IntrinsicSum Q j e m) (rr : IntrinsicSum Q r r u) (lv : am_mul Q e o l v n) :
    CountDvd Q e o r m ∧ Within Q e o u m ∧
      ∃ g, rc_count Q e o g ∧ (¬ SameRow Q g o) ∧ IntrinsicSum Q i g n ∧ CountDvd Q e o a g := by
  have law := an_group w
  have hd := rc_succ (count_one w) two
  have dl := residue_gap_dvd w hd hl (an_swap w le) (residue_symm (op_odd w two hr.1 odd))
  obtain ⟨j',_,qj⟩ := cd_mul w (rc_succ hp.1 pe) hj
  obtain ⟨c,_,rb⟩ := cd_mul w hr.1 hb
  obtain ⟨v',yu⟩ := law.reversible.toProbeSum.total y j'
  have bj := ad_right w law pe pj am_one_left qj
  have xb := ad_right w law le lb am_one_left rb
  have rv := cd_add w (show CountDvd Q e o r y from ⟨a,ha,ra⟩) (cd_trans w rq ⟨j,hj,qj⟩) yu
  have cz := raq_medial w xe bj xb (an_swap w je) yu
  have rm := cd_diff w hr.1 (rc_succ hj je) ⟨b,hb,rb⟩ rv cz
  have diff : ¬ SameRow Q m r := fun mr =>
    ov (cd_trans w (cd_move w dl am_refl (rc_injective w le je (am_rev mr))) ⟨i,hi,ji⟩)
  refine ⟨rm,op_twice w hr.1 (roc_live w hj je) rm diff rr,?_⟩
  have nv : ¬ SameRow Q v o := fun vo => ov (cd_zero w hd vo)
  have iv := divisor_within w hi nv ⟨j,hj,aq_comm w ji (cd_axis w hi)⟩
  obtain ⟨s,hs,ns,es⟩ := op_mixed_pred w two hr hl le dl
  obtain ⟨c',_,sv⟩ := cd_mul w hs hv
  have vn : Smaller Q e o v n :=
    ⟨c',count_mul w hs hv sv,aq_live w sv ns nv,ad_right w law es am_one_left sv lv⟩
  obtain ⟨g,hg,ng,ig⟩ := (op_bound w (count_mul w hl hv lv) hi).resolve_left
    (fun ni => read_no_back w vn (within_trans w ni iv))
  exact ⟨g,hg,ng,ig,op_seven_scan w hr ha hp pj pe hv qv az hl lb ra xe lv hi ji hg ig⟩

#print axioms op_scale_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
