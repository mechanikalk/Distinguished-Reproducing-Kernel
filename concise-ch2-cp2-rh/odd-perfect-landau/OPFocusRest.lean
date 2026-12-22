import OPFocusExact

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


/-- Once the first reading is exactly p, the second is A times
    an odd nonunit u. The same u returns in twice the remainder. -/
theorem op_focus_rest {W J F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hW : rc_count Q e o W) (wd : am_mul Q e o W d J)
    (wp : am_mul Q e o W p F) (vf : Within Q e o v F)
    (hp : CountPrime Q e o p) (op' : ¬ CountDvd Q e o d p) (pe : IntrinsicSum Q p e q)
    (hr : CountPrime Q e o r) (odd : ¬ CountDvd Q e o d r)
    (pow : rpow_at Q e o r k a) (power : DivisorRead Q e o a h b) (bp : SameRow Q b p)
    (base : DivisorRead Q e o n c i) (iv : SameRow Q i v) (on' : ¬ CountDvd Q e o d n)
    (an' : am_mul Q e o a n m) (qv : am_mul Q e o q v z) (mm : IntrinsicSum Q m m z) :
    ∃ u g, rc_count Q e o u ∧ (¬ SameRow Q u e) ∧ (¬ CountDvd Q e o d u) ∧
      Smaller Q e o u J ∧ am_mul Q e o a u i ∧ IntrinsicSum Q n n g ∧ am_mul Q e o q u g := by
  have one := count_one w
  have hd := rc_succ one two
  have hq := rc_succ hp.1 pe
  obtain ⟨hn,_,hi⟩ := count_read_counts w base.2
  have ni := (divisor_prefix_live w hn base.2 base.1).2
  have ha := (count_read_counts w power.2).1
  have am : CountDvd Q e o a m := ⟨n,hn,an'⟩
  have qi := am_move w qv am_refl (am_rev iv) am_refl
  obtain ⟨u,hu,au⟩ := op_nine_unit w two hr odd pow power hp bp pe hi qi (cd_add w am am mm)
  obtain ⟨g,nn⟩ := (an_group w).reversible.toProbeSum.total n n
  obtain ⟨s,_,qu⟩ := cd_mul w hq hu
  have as' := op_reassociate w au (aq_comm w qu (cd_axis w hu)) (aq_comm w qi (cd_axis w hi))
  have ag := op_reassociate w an' (aq_comm w ((ri_double w two).mpr nn) (cd_axis w hn))
    (aq_comm w ((ri_double w two).mpr mm) (cd_axis w (count_mul w ha hn an')))
  have sg := (am_cancel w power.1 as' ag).mpr am_refl
  have qg := am_move w qu am_refl am_refl sg
  have vi := within_trans w (show Within Q e o i v from
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr iv⟩) vf
  have pb := am_move w (am_one_right w (cd_axis w hp.1)) am_refl am_refl (am_rev bp)
  have small := op_scale_free w two hW wd wp vi hr pow power hp one pb hi ni hu au (cd_self w hi)
  have oq := residue_add_right w hd (roc_live w one two)
    (op_odd w two hp.1 op') one pe two
  obtain ⟨f',hf,df⟩ := residue_dvd_transport w hd (residue_symm oq) (cd_self w hd)
  obtain ⟨j,_,fu⟩ := cd_mul w hf hu
  have jn := (am_cancel w (roc_live w one two) (op_reassociate w df fu qg)
    ((ri_double w two).mpr nn)).mpr am_refl
  have ou := fun du => on' (cd_trans w du ⟨f',hf,am_move w (aq_comm w fu (cd_axis w hu))
    am_refl am_refl jn⟩)
  refine ⟨u,g,hu,?_,ou,small,au,nn,qg⟩
  intro ue
  have ia := am_congr w au (am_one_right w (cd_axis w ha)) am_refl ue
  have gq := am_congr w qg (am_one_right w (cd_axis w hq)) am_refl ue
  have rd : ¬ CountDvd Q e o r d := by
    rintro ⟨j,hj,rj⟩
    have je := (factor_two w hr.1 hj two rj).resolve_left hr.2.2.1
    exact odd (cd_move w (cd_self w hd) am_refl
      (am_congr w rj (am_one_right w (cd_axis w hr.1)) am_refl je))
  exact op_cycle_impossible w two three four hr rd pow power hp bp base ia pe
    ((ag_rows w am_refl am_refl gq).mp nn) on'

#print axioms op_focus_rest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
