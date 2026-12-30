import OPMixedRule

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

/-- The mixed sum at q exceeds the pure sum at z. The repeated
    length forces r ≤ q, so three copies of r cannot exceed q². -/
theorem op_mixed_high (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hr : CountPrime Q e o r) (rt : ¬ SameRow Q r t) (rr : am_mul Q e o r r p)
    (hz : CountPrime Q e o z) (zz : am_mul Q e o z z x)
    (left : DivisorRead Q e o x i u) (ur : SameRow Q u r)
    (hq : CountPrime Q e o q) (oq : ¬ CountDvd Q e o d q) (qq : am_mul Q e o q q y)
    (right : DivisorRead Q e o y j v) (rh : rpow_at Q e o r h b)
    (tb : am_mul Q e o t b v) (rv : CountDvd Q e o r v) :
    CountDvd Q e o p v := by
  have ht := count_prime_three w two three
  have hb := op_period_power_count w hr.1 rh
  have ne : ¬ SameRow Q b e := by
    intro be
    have vt := am_congr w tb (am_one_right w (cd_axis w ht.1)) am_refl be
    obtain ⟨k,hk,rk⟩ := cd_move w rv am_refl vt
    have ke := (ht.2.2.2 r k hr.1 hk rk).resolve_left hr.2.2.1
    exact rt (am_congr w (am_one_right w (cd_axis w hr.1)) rk am_refl (am_rev ke))
  have first := rpow_succ (rpow_one w (cd_axis w hz.1)) two zz
  have second := rpow_succ (rpow_one w (cd_axis w hq.1)) two qq
  have zq : Smaller Q e o z q := by
    apply (op_bound w hq.1 hz.1).resolve_left
    intro qz
    have vu := (op_exact_monotone w hq hz qz second first right left).1
    have vr : Within Q e o v r := within_trans w vu ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr ur⟩
    have nv := (divisor_prefix_live w (count_read_counts w right.2).1 right.2 right.1).2
    have same := count_bound_antisymm w vr (divisor_within w hr.1 nv rv)
    exact (hr.2.2.2 t b ht.1 hb (am_move w tb am_refl am_refl same)).elim ht.2.2.1 ne
  have rq := (op_repeated_return w hz hq hr first left ur second right rv zq).1
  have br : ¬ SameRow Q b r := by
    intro eq
    obtain ⟨l,five⟩ := (an_group w).reversible.toProbeSum.total t d
    have low := (op_odd_prime_gap w two three five hq oq).1
    obtain ⟨m,_,tq⟩ := cd_mul w ht.1 hq.1
    have vm := op_within_mul w ht.1 rq (am_move w tb am_refl eq am_refl) tq
    have my := op_within_mul w hq.1 low (aq_comm w tq (cd_axis w hq.1)) qq
    exact read_no_back w ((op_repeated_scan w hq second right).1 (roc_live w (count_one w) two))
      (within_trans w vm my)
  exact cd_trans w ((op_pure_twice w hr rh rr hb (cd_self w hb) ne).resolve_left br)
    ⟨t,ht.1,aq_comm w tb (cd_axis w hb)⟩

#print axioms op_mixed_high
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
