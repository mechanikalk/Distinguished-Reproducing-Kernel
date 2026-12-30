import OPHeptRest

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

/-- For any common exponent at least two, an exact block
    with reading r puts the larger mixed base at or above r.
    The mixed reading must then contain the square of r. -/
theorem op_hept_high {F : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (ht : CountPrime Q e o F) (dg : Within Q e o d g)
    (hr : CountPrime Q e o r) (rt : ¬ SameRow Q r F) (rr : am_mul Q e o r r p)
    (hz : CountPrime Q e o z) (first : rpow_at Q e o z g x)
    (left : DivisorRead Q e o x i u) (ur : SameRow Q u r)
    (hq : CountPrime Q e o q) (low : Within Q e o F q) (second : rpow_at Q e o q g y)
    (right : DivisorRead Q e o y j v) (rh : rpow_at Q e o r h b)
    (tb : am_mul Q e o F b v) (rv : CountDvd Q e o r v) :
    CountDvd Q e o p v := by
  have hb := op_period_power_count w hr.1 rh
  have ne : ¬ SameRow Q b e := by
    intro be
    have vt := am_congr w tb (am_one_right w (cd_axis w ht.1)) am_refl be
    obtain ⟨k,hk,rk⟩ := cd_move w rv am_refl vt
    have ke := (ht.2.2.2 r k hr.1 hk rk).resolve_left hr.2.2.1
    exact rt (am_congr w (am_one_right w (cd_axis w hr.1)) rk am_refl (am_rev ke))
  have zq : Smaller Q e o z q := by
    apply (op_bound w hq.1 hz.1).resolve_left
    intro qz
    have vu := (op_exact_monotone w hq hz qz second first right left).1
    have vr : Within Q e o v r := within_trans w vu ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ur⟩
    have nv := (divisor_prefix_live w (count_read_counts w right.2).1 right.2 right.1).2
    have same := count_bound_antisymm w vr (divisor_within w hr.1 nv rv)
    exact (hr.2.2.2 F b ht.1 hb (am_move w tb am_refl am_refl same)).elim ht.2.2.1 ne
  have rq := (op_repeated_return w hz hq hr first left ur second right rv zq).1
  have br : ¬ SameRow Q b r := by
    intro eq
    obtain ⟨a,ha,qq⟩ := cd_mul w hq.1 hq.1
    have sq := rpow_succ (rpow_one w (cd_axis w hq.1)) two qq
    obtain ⟨c,hc,dc⟩ := dg
    obtain ⟨a',_,qc,_⟩ := rpow_total w (cd_axis w hq.1) hc
    have ax := (rpow_add_iff w sq qc dc).mp second
    have ay := divisor_within w ha right.1
      (show CountDvd Q e o a y from ⟨a',op_period_power_count w hq.1 qc,ax⟩)
    have ng : ¬ SameRow Q g o := fun go => roc_live w (count_one w) two
      (ro_proper w (roc_nonnegative w (rc_succ (count_one w) two)) (roc_nonnegative w hc)
        ((ag_rows w am_refl am_refl go).mp dc)).1
    obtain ⟨m,_,tq⟩ := cd_mul w ht.1 hq.1
    have vm := op_within_mul w ht.1 rq (am_move w tb am_refl eq am_refl) tq
    have my := op_within_mul w hq.1 low (aq_comm w tq (cd_axis w hq.1)) qq
    exact read_no_back w ((op_repeated_scan w hq second right).1 ng)
      (within_trans w vm (within_trans w my ay))
  exact cd_trans w ((op_pure_twice w hr rh rr hb (cd_self w hb) ne).resolve_left br)
    ⟨F,ht.1,aq_comm w tb (cd_axis w hb)⟩

#print axioms op_hept_high
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
