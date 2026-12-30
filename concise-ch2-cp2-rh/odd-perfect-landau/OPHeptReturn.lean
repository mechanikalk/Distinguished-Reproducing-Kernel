import OPHeptConstraint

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

/-- The same correction applies for both possible lengths of the
    mixed reading. The square complement supplies the rule for
    its prime divisors even at the multiplier F itself. -/
theorem op_hept_return {F E J H B N : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hf : CountPrime Q e o F) (he : CountPrime Q e o E) (le : IntrinsicSum Q J e E)
    (dl : Within Q e o d J) (oe : ¬ CountDvd Q e o d E) (re : ¬ SameRow Q r E)
    (hr : CountPrime Q e o r) (rd : ¬ CountDvd Q e o r d)
    (pow : rpow_at Q e o r k a) (first : DivisorRead Q e o a h b)
    (hp : CountPrime Q e o p) (bp : SameRow Q b p)
    (hx : rc_count Q e o x) (xx : IntrinsicSum Q x x n) (pe : IntrinsicSum Q p e n)
    (tx : am_mul Q e o F x m) (nm : ¬ SameRow Q m o)
    (odd : ¬ CountDvd Q e o d m) (rt : ¬ SameRow Q r F)
    (hq : CountPrime Q e o q) (qf : ¬ SameRow Q q F) (low : Within Q e o F q)
    (full : rpow_at Q e o q J y) (yv : am_mul Q e o y v m) (scan : DivisorRead Q e o y i z)
    (rh : rpow_at Q e o r H B) (fb : am_mul Q e o F B z) (rz : CountDvd Q e o r z)
    (hy' : rc_count Q e o N) (yy : am_mul Q e o N N v)
    (read : DivisorRead Q e o v c s) (sa : CountDvd Q e o s a) :
    am_mul Q e o F r z ∧ ∃ H V U Z, rc_count Q e o H ∧ IntrinsicSum Q H e q ∧
      am_mul Q e o F H V ∧ am_mul Q e o J V U ∧ IntrinsicSum Q U U Z ∧
      CongruentCount Q e o r E Z := by
  obtain ⟨P,hP,rr⟩ := cd_mul w hr.1 hr.1
  have once := op_cycle_once w two hr rd pow first hp bp hx pe xx rr
  have hy := op_period_power_count w hq.1 full
  have hv := (count_read_counts w read.2).1
  have vm : CountDvd Q e o v m := ⟨y,hy,aq_comm w yv (cd_axis w hv)⟩
  have ov : ¬ CountDvd Q e o d v := fun dv => odd (cd_trans w dv vm)
  have no := (multiplicity_power w hq full F).2 qf
  have tv := (count_euclid w hf hy hv yv (show CountDvd Q e o F m from ⟨x,hx,tx⟩)).resolve_left
    (fun fy => (multiplicity_support w hf no).mp fy am_refl)
  obtain ⟨p',_,qy⟩ := cd_mul w hq.1 hy
  have qe := (op_power_hit w hq hr full scan qy le).1.mpr (.inr rz)
  obtain ⟨v',_,tq⟩ := cd_mul w hf.1 hq.1
  have vv := op_mixed_row w hr hf.1 hq.1 hy hv tx once.1 yv qy qe tq
  have qt := rpow_succ full le qy
  have nx : ¬ SameRow Q x o := fun xo => nm ((am_zero w tx).mpr (.inr xo))
  obtain ⟨g,s',a',hg,rg,eg,hs,se,rs,gg⟩ :=
    op_cycle_coefficient w two hr rd pow first hp bp hx nx pe xx
  have none := op_hept_exact w two three hf he le dl oe re hr rd pow rr read sa hq qt qe tq vv tv ov
    (fun _ => op_quint_rule w two hf hr pow first bp hx xx pe tx vm hy' yy)
    rt low full scan rh fb rz yv tx hg rg eg hs se rs gg
  obtain ⟨fv,ft⟩ := op_quint_period w two hf hr rd pow rr read sa none
  have free := ft tv
  obtain ⟨m',hm,tm⟩ := tv
  have back := op_mixed_free_div w hr hP (aq_live w rr hr.2.1 hr.2.1) hm tm free fv
  obtain ⟨u',_,ym⟩ := cd_mul w hy hm
  have tu := op_reassociate w tm (aq_comm w ym (cd_axis w hm)) (aq_comm w yv (cd_axis w hv))
  have ux := (am_cancel w hf.2.1 tu tx).mpr am_refl
  exact op_hept_constraint w hf he le hr rt re rr hg rg eg hs se rs gg once.1 once.2
    hq full scan rh fb rz hm (am_move w ym am_refl am_refl ux) back

#print axioms op_hept_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
