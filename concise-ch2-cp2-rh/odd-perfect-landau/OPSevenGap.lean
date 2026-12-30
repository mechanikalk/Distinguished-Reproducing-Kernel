import OPSevenScan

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

/-- The old scan gap covers three copies of A. Unless j+1=2r,
    three copies of that gap fit in jv. At equality the factor
    calculation gives A≤v and j≥9. -/
theorem op_seven_gap {L N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e L) (five : IntrinsicSum Q t d f')
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b)
    (ob : ¬ CountDvd Q e o d b) (hp : CountPrime Q e o p)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (hv : rc_count Q e o v) (ov : ¬ CountDvd Q e o d v) (div : CountDvd Q e o j v)
    (pe : IntrinsicSum Q p e q) (qv : am_mul Q e o q v z) (az : CountDvd Q e o a z)
    (jv : am_mul Q e o j v u) (rq : CountDvd Q e o r q)
    (tt : am_mul Q e o t t N) (na : am_mul Q e o N a c) : Within Q e o c u := by
  have law := an_group w
  have hd := rc_succ (count_one w) two
  have nv : ¬ SameRow Q v o := fun vo => ov (cd_zero w hd vo)
  have oj : ¬ CountDvd Q e o d j := fun dj => ov (cd_trans w dj div)
  obtain ⟨ha,_,hb⟩ := count_read_counts w power.2
  obtain ⟨i',hi,ji⟩ := div
  obtain ⟨l,hl,le⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have dl := residue_gap_dvd w hd hl (an_swap w le) (residue_symm (op_odd w two hr.1 odd))
  have el := op_mixed_pred w two hr hl le dl
  obtain ⟨x,_,lb⟩ := cd_mul w hl hb
  obtain ⟨y,_,ra⟩ := cd_mul w hr.1 ha
  have xe := op_geometric w hr pow power le ra lb
  have lj := op_donor_back w hr ha hb hj hp pj pe rq le lb ra xe
  have nj : ¬ SameRow Q j e := fun je =>
    read_no_back w el (within_trans w lj ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr je⟩)
  obtain ⟨s,hs,ns,es⟩ := el
  obtain ⟨n,hn,lv⟩ := cd_mul w hl hv
  have iv := divisor_within w hi nv ⟨j,hj,aq_comm w ji (cd_axis w hi)⟩
  obtain ⟨c',_,sv⟩ := cd_mul w hs hv
  have vn : Smaller Q e o v n :=
    ⟨c',count_mul w hs hv sv,aq_live w sv ns nv,ad_right w law es am_one_left sv lv⟩
  obtain ⟨g,hg,_,ig⟩ := (op_bound w hn hi).resolve_left
    (fun ni => read_no_back w vn (within_trans w ni iv))
  have ag := op_seven_scan w hr ha hp pj pe hv qv az hl lb ra xe lv hi ji hg ig
  have ht := rc_succ hd three
  obtain ⟨w',_,tl⟩ := cd_mul w ht hl
  rcases op_seven_back w two three hl hr ha hb hj hp pj pe rq le lb ra xe dl oj tl with large|lr
  · have dn := cd_trans w dl (show CountDvd Q e o l n from ⟨v,hv,lv⟩)
    have og : ¬ CountDvd Q e o d g := fun dg' => ov (cd_trans w
      (cd_diff w hd hi dg' dn (an_swap w ig)) ⟨j,hj,aq_comm w ji (cd_axis w hi)⟩)
    have ga := op_donor_unequal w two hr odd pow power ob hj oj
      ⟨p,hp.1,aq_comm w pj (cd_axis w hj)⟩ nj hi ji hl le lv ig
    obtain ⟨i,_,ta⟩ := cd_mul w ht ha
    have low : Within Q e o i n := within_trans w (op_odd_multiple w two three ha og ag ga ta)
      ⟨i',hi,an_swap w ig⟩
    obtain ⟨b',_,tn⟩ := cd_mul w ht hn
    exact within_trans w (op_within_mul w ht low (op_reassociate w tt ta na) tn)
      (op_target_bound w hv large (am_compose w tl lv tn) jv
        ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩)
  have jb : CountDvd Q e o j b := ⟨p,hp.1,aq_comm w pj (cd_axis w hj)⟩
  obtain ⟨rt,nj'⟩ := op_seven_small w two three four five hr odd pow power ob jb le lr tt
  have av := op_seven_factor w two three hr rt pow hl le lr hi ji hv nv lv ig ag
  exact op_mul_limits w hj ha nj' av na jv

#print axioms op_seven_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
