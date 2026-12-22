import OPFifthRead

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


/-- If the short reading carries a prime of the grouped reading,
    the base returns to one there. This accounts for five only.
    The other shared prime must come from the multiplier. -/
theorem op_fifth_force {F H R L U Z : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p)
    (short : rpow_at Q e o p j y) (part : DivisorRead Q e o y i v)
    (je : IntrinsicSum Q j e R) (py : am_mul Q e o p y a)
    (long : rpow_at Q e o p k x) (full : DivisorRead Q e o x h b)
    (ke : IntrinsicSum Q k e L) (rf : am_mul Q e o R F L)
    (block : OPFifthBlock Q e o a H)
    (base : DivisorRead Q e o m c s) (om : ¬ CountDvd Q e o d m) (os : ¬ CountDvd Q e o d s)
    (hU : rc_count Q e o U) (ub : am_mul Q e o U b Z) (mm : IntrinsicSum Q m m Z)
    (hn : rc_count Q e o n) (hr : rc_count Q e o r) (nr : am_mul Q e o n r H)
    (left : ¬ ∃ u, rc_count Q e o u ∧ am_mul Q e o u u n)
    (right : ¬ ∃ u, rc_count Q e o u ∧ am_mul Q e o u u r)
    (apart : ∀ q, CountPrime Q e o q → (¬ CountDvd Q e o q d) →
      CountDvd Q e o q n → CountDvd Q e o q r → False) :
    ∃ q, CountPrime Q e o q ∧ CountDvd Q e o q U ∧ CountDvd Q e o q H ∧
      (¬ SameRow Q q F) ∧ CongruentCount Q e o F q e := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have pd : CountPrime Q e o d := ⟨hd,nd,fun de => am_one_live w (rc_injective w two
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
    fun _ _ ha hb ab => factor_two w ha hb two ab⟩
  have hv := (count_read_counts w part.2).2.2
  have hH := count_mul w hn hr nr
  have vh := op_fifth_read w two three four five hp short part je py long full ke rf block hH
  obtain ⟨l',hl,uv⟩ := cd_mul w hU hv
  have lh := am_compose w uv vh ub
  have ae := op_period_raise w hd nd (op_odd w two hp.1 odd) (rpow_succ short je py)
  have dm := (ri_double w two).mpr mm
  obtain ⟨g,hg,dg⟩ := (count_euclid w pd hl hH lh ⟨m,(count_read_counts w base.2).1,dm⟩).resolve_right
    (op_fifth_odd w two three four five ae block)
  obtain ⟨s',_,gh⟩ := cd_mul w hg hH
  have gm := am_move w gh am_refl am_refl ((am_cancel w nd (op_reassociate w dg gh lh) dm).mpr am_refl)
  obtain ⟨q,hq,ne,qh,qg⟩ := op_fifth_pick w two three four five base om os hn hr hg nr
    (aq_comm w gm (cd_axis w hH)) left right apart
  have ql := cd_trans w qg (show CountDvd Q e o g l' from ⟨d,hd,aq_comm w dg (cd_axis w hg)⟩)
  have qu := (count_euclid w hq hU hv uv ql).resolve_right fun qv =>
    ne (op_fifth_unit w two three four five hq block qh ((op_power_hit w hp hq short part py je).1.mpr (.inr qv)))
  obtain ⟨l'',hl'',le⟩ := (rc_cases hp.1).resolve_left hp.2.1
  obtain ⟨u,hu,lv⟩ := cd_mul w hl'' hv
  exact ⟨q,hq,qu,qh,ne,op_fifth_class w two three four five hq hu
    (op_geometric w hp short part le py lv) block qh ne⟩

#print axioms op_fifth_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
