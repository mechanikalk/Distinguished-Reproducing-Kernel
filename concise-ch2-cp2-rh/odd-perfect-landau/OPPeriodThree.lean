import OPThreePowers

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- If t·p^a is one modulo q, the hit of q on the sum for p^k
    forces t to return to one at the same length k+1 as p. -/
theorem op_period_three_return (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (pa : rpow_at Q e o p a u) (tu : am_mul Q e o t u x)
    (xe : CongruentCount Q e o q x e)
    (pow : rpow_at Q e o p k g) (power : DivisorRead Q e o g h s)
    (qs : CountDvd Q e o q s) (ke : IntrinsicSum Q k e j)
    (tv : rpow_at Q e o t j v) (hv : rc_count Q e o v) : CongruentCount Q e o q v e := by
  obtain ⟨z,_,pg⟩ := cd_mul w hp.1 (count_read_counts w power.2).1
  have ze := (op_power_hit w hp hq pow power pg ke).1.mpr (.inr qs)
  obtain ⟨c,hc,uc,ce⟩ := op_local_iterate w hq.1 hq.2.1 (rpow_succ pow ke pg) ze pa
  obtain ⟨y,_,vc⟩ := cd_mul w hv hc
  have ye := op_unit_power w hq xe ((rpow_product w tu tv uc).mpr vc)
  have yv := residue_mul_right w hq.1 hq.2.1 ce hv (aq_comm w vc (cd_axis w hc)) am_one_left
  exact residue_trans w hq.1 (residue_symm yv) ye

/-- If the square of a positive power y of three returns to one,
    q divides y−1 or y+1. The predecessor is positive and the
    successor is even, so the odd prime q is at most y. -/
theorem op_period_three_half (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hq : CountPrime Q e o q) (odd : ¬ CountDvd Q e o d q)
    (nb : ¬ SameRow Q b o) (ty : rpow_at Q e o t b y)
    (yy : am_mul Q e o y y v) (ve : CongruentCount Q e o q v e) :
    Within Q e o q y := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have pd : CountPrime Q e o d :=
    ⟨hd,nd,fun de => am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 de),
      fun _ _ hi hj => factor_two w hi hj two⟩
  have ht := count_prime_three w two three
  have tally := (multiplicity_power w ht ty t).1 am_refl
  obtain ⟨hy,ny⟩ := tally_input w tally
  obtain ⟨i,hi,ie⟩ := (rc_cases hy).resolve_left ny
  have ni : ¬ SameRow Q i o := by
    intro io
    have ey := (rc_add_zero w io).mp (an_swap w ie)
    obtain ⟨r,hr,tr⟩ := (multiplicity_support w ht tally).mpr nb
    exact ht.2.2.1 (factor_one w ht.1 hr (am_move w tr am_refl am_refl (am_rev ey))).1
  obtain ⟨z,yz⟩ := (an_group w).reversible.toProbeSum.total y e
  rcases fixed_unit_factors w hq hi ie yz yy ve with qi|qz
  · exact within_trans w (divisor_within w hq.1 ni qi) ⟨e,one,ie⟩
  have te := residue_symm (residue_add_multiple w one hd nd one
    (am_one_right w (cd_axis w hd)) (an_swap w three))
  have zd := residue_add_right w hd nd (op_unit_power w pd te ty) one yz two
  have dz := residue_dvd_transport w hd (residue_symm zd) (cd_self w hd)
  exact (odd_upper w yz (divisor_within w hq.1 (roc_live w hy yz) qz)).resolve_right
    (fun eq => odd (cd_move w dz am_refl (am_rev eq)))

/-- If 3·p^a = q(q+1)+1 and q divides the sum for p^k,
    an even length j = k+1 forces q² ≤ 3^j. -/
theorem op_period_three (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q) (odd : ¬ CountDvd Q e o d q)
    (pa : rpow_at Q e o p a u) (qq : am_mul Q e o q q r)
    (qe : IntrinsicSum Q q e i) (qi : am_mul Q e o q i m)
    (me : IntrinsicSum Q m e x) (tu : am_mul Q e o t u x)
    (pow : rpow_at Q e o p k g) (power : DivisorRead Q e o g h s)
    (qs : CountDvd Q e o q s) (ke : IntrinsicSum Q k e j)
    (hb : rc_count Q e o b) (bb : IntrinsicSum Q b b j)
    (tv : rpow_at Q e o t j v) : Within Q e o r v := by
  have ht := count_prime_three w two three
  have hv := (tally_input w ((multiplicity_power w ht tv t).1 am_refl)).1
  have xe := residue_symm (residue_add_multiple w (count_one w) hq.1 hq.2.1
    (rc_succ hq.1 qe) qi (an_swap w me))
  have ve := op_period_three_return w hp hq pa tu xe pow power qs ke tv hv
  have nb : ¬ SameRow Q b o := fun bo => roc_live w (rpow_count pow) ke
    (am_trans (am_rev ((rc_add_zero w bo).mp bb)) bo)
  obtain ⟨y,_,ty,_⟩ := rpow_total w (cd_axis w ht.1) hb
  have hy := (tally_input w ((multiplicity_power w ht ty t).1 am_refl)).1
  have yy := (rpow_add_iff w ty ty bb).mp tv
  have qy := op_period_three_half w two three hq odd nb ty yy ve
  obtain ⟨z,_,yq⟩ := cd_mul w hy hq.1
  exact op_target_bound w hq.1 qy qq yq (op_within_mul w hy qy yq yy)

#print axioms op_period_three_return
#print axioms op_period_three_half
#print axioms op_period_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
