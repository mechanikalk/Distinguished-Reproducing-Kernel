import OPScaleStrip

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


/-- In the returning case form G=(r−1)v−i with v=ji.
    The odd length of the geometric reading excludes G=A.
    Retain both rA ≤ 2G and 2r ≤ j+1 at this same power. -/
theorem op_scale_edge (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (ob : ¬ CountDvd Q e o d b) (hp : CountPrime Q e o p)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v)
    (hi : rc_count Q e o i) (ji : am_mul Q e o j i v)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z) (az : CountDvd Q e o a z)
    (rq : CountDvd Q e o r q) (hl : rc_count Q e o l) (le : IntrinsicSum Q l e r)
    (lb : am_mul Q e o l b x) (ra : am_mul Q e o r a y) (xe : IntrinsicSum Q x e y)
    (je : IntrinsicSum Q j e m) (rr : IntrinsicSum Q r r u) (lv : am_mul Q e o l v n) :
    Within Q e o u m ∧ ∃ g c, IntrinsicSum Q i g n ∧ CountDvd Q e o a g ∧
      IntrinsicSum Q g g c ∧ Within Q e o y c := by
  have hd := rc_succ (count_one w) two
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨_,um,g,_,ng,ig,ag⟩ :=
    op_scale_return w two hr odd ha hb hp hj pj hv ov hi ji pe qv az rq hl le lb ra xe je rr lv
  have oj : ¬ CountDvd Q e o d j := fun dj => ov (cd_trans w dj ⟨i,hi,ji⟩)
  have dl := residue_gap_dvd w hd hl (an_swap w le) (residue_symm (op_odd w two hr.1 odd))
  have lj := op_donor_back w hr ha hb hj hp pj pe rq le lb ra xe
  have nj : ¬ SameRow Q j e := fun je' => read_no_back w (op_mixed_pred w two hr hl le dl)
    (within_trans w lj ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr je'⟩)
  have ga := op_donor_unequal w two hr odd pow power ob hj oj
    ⟨p,hp.1,aq_comm w pj (cd_axis w hj)⟩ nj hi ji hl le lv ig
  obtain ⟨s,hs,ls⟩ := cd_mul w hl hj
  have nl : ¬ SameRow Q l o := fun lo =>
    hr.2.2.1 (am_rev ((rc_add_zero w lo).mp (an_swap w le)))
  obtain ⟨a',hf,fe⟩ := (rc_cases hs).resolve_left (aq_live w ls nl (fun jo => oj (cd_zero w hd jo)))
  obtain ⟨t,_,fi⟩ := cd_mul w hf hi
  have it := ad_right w (an_group w) (an_swap w fe) am_one_left fi (am_compose w ls ji lv)
  have fg := am_move w fi am_refl am_refl ((an_group w).cancel it ig am_refl)
  obtain ⟨c,gg⟩ := (an_group w).reversible.toProbeSum.total g g
  exact ⟨um,g,c,ig,ag,gg,op_scale_double_gap w two hr pow hl le hj ls hf fe hi fg ng ag ga ra gg⟩

#print axioms op_scale_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
