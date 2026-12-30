import OPQuadSingle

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

/-- For every prime divisor p of a positive odd perfect count n,
    four copies of p³ lie strictly below n. A repeated prime
    already gives 3p⁴ < n from the dividing power p². -/
theorem op_quad_cube (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q t d f')
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n)
    (pp : am_mul Q e o p p a) (ap : am_mul Q e o a p b)
    (lb : am_mul Q e o l b j) : Smaller Q e o j n := by
  have one := count_one w
  have hd := rc_succ one two
  have ht := rc_succ hd three
  have hl := rc_succ ht four
  have ha := count_mul w hp.1 hp.1 pp
  have hb := count_mul w ha hp.1 ap
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp pn)
  obtain ⟨m,hm,pm⟩ := id pn
  rcases cd_decide w hp.1 hm with ⟨k,hk,pk⟩|free
  · have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
    have an : CountDvd Q e o a n := ⟨k,hk,am_compose w pp pk pm⟩
    obtain ⟨h,hh,aa⟩ := cd_mul w ha ha
    obtain ⟨y,_,th⟩ := cd_mul w ht hh
    have drop := op_triple_limit w two three four (bezout_translate w two four five)
      read odd perfect hp pow (roc_live w one two) an aa th
    obtain ⟨u,_,tp⟩ := cd_mul w ht hp.1
    have dt : Within Q e o d t := ⟨e,one,three⟩
    have low := (op_odd_prime_gap w two three five hp op').1
    have lu := op_mul_limits w ht hd dt (within_trans w dt low) (op_four w two three four) tp
    have bp := am_compose w ap pp aa
    have ub := am_compose w tp (aq_comm w bp (cd_axis w hp.1)) th
    have jy := op_within_mul w hb lu (aq_comm w lb (cd_axis w hb)) (aq_comm w ub (cd_axis w hb))
    exact (op_bound w (count_read_counts w read.2).1 (count_mul w hl hb lb)).resolve_left
      fun nj => read_no_back w drop (within_trans w nj jy)
  obtain ⟨v,_,la⟩ := cd_mul w hl ha
  have vm := op_quad_single w two three four five read odd perfect hp hm pm free pp la
  have vp := am_compose w la ap lb
  exact op_growth_three_scale w hp.1 hp.2.1 vm (aq_comm w vp (cd_axis w hp.1)) pm

#print axioms op_quad_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
