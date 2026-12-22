import OPFocusGrowth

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


/-- For pj=st the factor opposite the one hit by p fits inside j.
    Consequently any count below both s and t is at most j. -/
theorem op_focus_prime_pair (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (hj : rc_count Q e o j) (pj : am_mul Q e o p j b)
    (nb : ¬ SameRow Q b o) (hs : rc_count Q e o s) (ht : rc_count Q e o t)
    (st : am_mul Q e o s t b) (cs : Within Q e o c s) (ct : Within Q e o c t) :
    Within Q e o c j := by
  rcases count_euclid w hp hs ht st ⟨j,hj,pj⟩ with ps|pt
  · have ns : ¬ SameRow Q s o := fun so => nb ((am_zero w st).mpr (.inl so))
    obtain ⟨u,_,pu⟩ := cd_mul w hp.1 ht
    have ub := op_within_mul w ht (divisor_within w hp.1 ns ps)
      (aq_comm w pu (cd_axis w ht)) (aq_comm w st (cd_axis w ht))
    exact within_trans w ct (op_limit_cancel w hp.1 hp.2.1 ht hj pu pj ub)
  have nt : ¬ SameRow Q t o := fun to' => nb ((am_zero w st).mpr (.inr to'))
  obtain ⟨u,_,pu⟩ := cd_mul w hp.1 hs
  have ub := op_within_mul w hs (divisor_within w hp.1 nt pt) (aq_comm w pu (cd_axis w hs)) st
  exact within_trans w cs (op_limit_cancel w hp.1 hp.2.1 hs hj pu pj ub)

/-- Let L=k+1 and xy=L with y>1. The shorter reading s at c=r^(x−1)
    divides the full reading b. Since c ≤ s ≤ r^x and 2x ≤ L,
    cs ≤ r^(2x−1) ≤ r^k ≤ b. Thus both s and b/s cover c.
    When b=pj this forces c ≤ j for every proper divisor x. -/
theorem op_focus_prime_power {L : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (power : DivisorRead Q e o a h b) (hp : CountPrime Q e o p)
    (hj : rc_count Q e o j) (pj : am_mul Q e o p j b) (ke : IntrinsicSum Q k e L)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y)
    (xy : am_mul Q e o x y L) (ny : ¬ SameRow Q y e)
    (le : IntrinsicSum Q l e x) (short : rpow_at Q e o r l c) :
    Within Q e o c j := by
  have plus := (an_group w).reversible.toProbeSum.total
  have one := count_one w
  have nL := roc_live w (rpow_count pow) ke
  have nx : ¬ SameRow Q x o := fun xo => nL ((am_zero w xy).mpr (.inl xo))
  have diff : ¬ SameRow Q L x := fun eq =>
    ny ((am_cancel w nx xy (am_one_right w (cd_axis w hx))).mpr eq)
  obtain ⟨i,xl⟩ := plus x l
  obtain ⟨m,xx⟩ := plus x x
  have ie := (rc_add_step w le xl).mp xx
  have div : CountDvd Q e o x L := ⟨y,hy,xy⟩
  have ik := (op_shift w (an_swap w ie) (an_swap w ke)).mp (op_twice w hx nL div diff xx)
  have hc := op_period_power_count w hr.1 short
  obtain ⟨f',s,scan,_,hs,_⟩ := divisor_read_exists w hc (op_pow_live w hr.2.1 short)
  obtain ⟨t,ht,st⟩ := op_length_dvd w hr short scan pow power le ke div
  have nb := (divisor_prefix_live w (count_read_counts w power.2).1 power.2 power.1).2
  have ns : ¬ SameRow Q s o := fun so => nb ((am_zero w st).mpr (.inl so))
  refine op_focus_prime_pair w hp hj pj nb hs ht st (op_sum_bound w scan) ?_
  obtain ⟨d,hd,de⟩ := (rc_cases hr.1).resolve_left hr.2.1
  have nd : ¬ SameRow Q d o := fun do' =>
    hr.2.2.1 (am_rev ((rc_add_zero w do').mp (an_swap w de)))
  obtain ⟨R,hR,rc⟩ := cd_mul w hr.1 hc
  obtain ⟨g,_,ds⟩ := cd_mul w hd hs
  have sr := within_trans w (divisor_within w hs (aq_live w ds nd ns)
    ⟨d,hd,aq_comm w ds (cd_axis w hs)⟩) ⟨e,one,op_geometric w hr short scan de rc ds⟩
  obtain ⟨u,_,cr⟩ := cd_mul w hc hR
  have ua := op_delete_pad w hr.1 hr.2.1
    (rpow_add w short (rpow_succ short le rc) (an_swap w xl) cr) ik pow
  obtain ⟨v,_,sc⟩ := cd_mul w hs hc
  have vu := op_within_mul w hc sr (aq_comm w sc (cd_axis w hc)) cr
  exact op_limit_cancel w hs ns hc ht sc st
    (within_trans w vu (within_trans w ua (op_sum_bound w power)))

#print axioms op_focus_prime_pair
#print axioms op_focus_prime_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
