import OPTriCorrection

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

/-- For q in class one at three the correction would put
    3r in q+14, strictly below the square reading 3r. -/
theorem op_tri_short_miss (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (hr : CountPrime Q e o r) (rt : ¬ SameRow Q r t) (hq : CountPrime Q e o q)
    (one : CongruentCount Q e o t q e) (full : rpow_at Q e o q d y)
    (scan : DivisorRead Q e o y i z) (tr : am_mul Q e o t r z)
    (hh : rc_count Q e o h) (he : IntrinsicSum Q h e q)
    (vv : am_mul Q e o t h v) (lu : am_mul Q e o l v u) (eq : CongruentCount Q e o r t u) :
    False := by
  have unit := count_one w
  have hd := rc_succ unit two
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  have law := an_group w
  have miss := op_distinct_free w ht hr (fun eq => rt (am_rev eq))
  have th := residue_gap_dvd w ht.1 hh (an_swap w he) (residue_symm one)
  have nh : ¬ SameRow Q h o := fun ho => hq.2.2.1 (am_rev ((rc_add_zero w ho).mp (an_swap w he)))
  have lq := (op_shift w (an_swap w four) (an_swap w he)).mpr (divisor_within w ht.1 nh th)
  obtain ⟨p,m,qe,qp,me⟩ := op_square_terms w two hq full scan am_refl
  obtain ⟨b,hb,lb⟩ := cd_mul w hl ht.1
  obtain ⟨k,bd⟩ := law.reversible.toProbeSum.total b d
  obtain ⟨g,qk⟩ := law.reversible.toProbeSum.total q k
  have rg := op_tri_correction w two three four hr hq miss hh he vv qe qp me tr lu eq lb bd qk
  obtain ⟨c,_,hc⟩ := cd_mul w hl hl
  have bl := ag_distrib w four lb (am_one_right w (cd_axis w hl)) hc
  have self : ∀ x, Within Q e o x x :=
    fun _ => ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩
  have dl : Within Q e o d l := ⟨d,hd,az_rotate w three two four⟩
  have qq := (rpow_step w (rpow_one w (cd_axis w hq.1)) two).mp full
  have ky := within_trans w (op_limit_add w (self b) dl bd bl)
    (op_mul_limits w hq.1 hl lq lq hc qq)
  have gm := op_limit_add w ky (self q) (an_swap w qk)
    (ag_distrib w qe qq (am_one_right w (cd_axis w hq.1)) qp)
  obtain ⟨a,ha⟩ := law.reversible.toProbeSum.total h b
  have ta := cd_add w th ⟨l,hl,aq_comm w lb (cd_axis w ht.1)⟩ ha
  have ag := op_grid_add w he bd qk ha (an_swap w three)
  have tg := cd_add w ta (cd_self w ht.1) ag
  obtain ⟨s,hs,ts⟩ := tg
  have rs := (count_euclid w hr ht.1 hs ts rg).resolve_left miss
  obtain ⟨j,hj,rj⟩ := rs
  have zg : CountDvd Q e o z g := ⟨j,hj,am_compose w tr rj ts⟩
  have ng : ¬ SameRow Q g o := fun go => hq.2.1
    (ro_proper w (roc_nonnegative w hq.1) (roc_nonnegative w (count_add w hb hd bd))
      ((ag_rows w am_refl am_refl go).mp qk)).1
  exact read_no_back w ⟨e,unit,am_one_live w,me⟩
    (within_trans w (divisor_within w (count_mul w ht.1 hr.1 tr) ng zg) gm)

#print axioms op_tri_short_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
