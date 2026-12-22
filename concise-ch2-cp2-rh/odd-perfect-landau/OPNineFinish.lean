import OPNineFinishSingle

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

/-- For every prime divisor p of an odd perfect count n,
    seven copies of p³ lie strictly below 2n. At a repeated
    prime, 7 ≤ 3p and the square reading gives 3p⁴ < 2n. -/
theorem op_nine_cube (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q t d f') (seven : IntrinsicSum Q t l i)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n)
    (pp : am_mul Q e o p p a) (ap : am_mul Q e o a p b)
    (ib : am_mul Q e o i b j) : Smaller Q e o j s := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hi := count_add w ht (rc_succ ht four) seven
  have ha := count_mul w hp.1 hp.1 pp
  have hb := count_mul w ha hp.1 ap
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp pn)
  obtain ⟨m,hm,pm⟩ := id pn
  rcases cd_decide w hp.1 hm with ⟨k,hk,pk⟩|free
  · have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
    have an : CountDvd Q e o a n := ⟨k,hk,am_compose w pp pk pm⟩
    obtain ⟨h,hh,aa⟩ := cd_mul w ha ha
    obtain ⟨y,_,th⟩ := cd_mul w ht hh
    have drop := op_three_powers w two three four read odd perfect hp pow (roc_live w one two) an aa th
    obtain ⟨x,six⟩ := (an_group w).reversible.toProbeSum.total t t
    obtain ⟨z,_,tt⟩ := cd_mul w ht ht
    have xz := ad_right w (an_group w) three ((ri_double w two).mpr six) am_one_left tt
    have iz := bezout_translate w (an_swap w three) (bezout_translate w four six seven) xz
    obtain ⟨u,_,tp⟩ := cd_mul w ht hp.1
    have low := (op_odd_prime_gap w two three five hp op').1
    have iu := within_trans w ⟨d,hd,iz⟩ (op_within_mul w ht low tt tp)
    have bp := am_compose w ap pp aa
    have ub := am_compose w tp (aq_comm w bp (cd_axis w hp.1)) th
    have jy := op_within_mul w hb iu (aq_comm w ib (cd_axis w hb)) (aq_comm w ub (cd_axis w hb))
    exact (op_bound w (count_read_counts w read.2).2.2 (count_mul w hi hb ib)).resolve_left
      fun sj => read_no_back w drop (within_trans w sj jy)
  obtain ⟨v,_,ia⟩ := cd_mul w hi ha
  obtain ⟨r,_,dm⟩ := cd_mul w hd hm
  have vr := op_nine_single w two three four five seven read odd perfect hp hm pm free pp ia dm
  have vp := am_compose w ia ap ib
  have rp := am_compose w dm (aq_comm w pm (cd_axis w hm)) ((ri_double w two).mpr perfect)
  exact op_growth_three_scale w hp.1 hp.2.1 vr (aq_comm w vp (cd_axis w hp.1))
    (aq_comm w rp (cd_axis w hp.1))

#print axioms op_nine_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
