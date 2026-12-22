import OPSevenSingle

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
    three copies of p³ lie strictly below n. -/
theorem op_seven_cube (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q t d f')
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n)
    (pp : am_mul Q e o p p a) (ap : am_mul Q e o a p b)
    (tb : am_mul Q e o t b j) : Smaller Q e o j n := by
  have hn := (count_read_counts w read.2).1
  have ha := count_mul w hp.1 hp.1 pp
  have hb := count_mul w ha hp.1 ap
  have ht := rc_succ (rc_succ (count_one w) two) three
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp pn)
  obtain ⟨m,hm,pm⟩ := id pn
  rcases cd_decide w hp.1 hm with ⟨k,hk,pk⟩|free
  · have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
    have an : CountDvd Q e o a n := ⟨k,hk,am_compose w pp pk pm⟩
    obtain ⟨h,hh,aa⟩ := cd_mul w ha ha
    have drop := op_power_square_limit w two three four read odd perfect hp pow an aa
    have tp := (op_odd_prime_gap w two three five hp op').1
    have bp := am_compose w ap pp aa
    exact (op_bound w hn (count_mul w ht hb tb)).resolve_left fun nj =>
      read_no_back w drop (within_trans w nj (op_within_mul w hb tp (aq_comm w tb (cd_axis w hb)) bp))
  obtain ⟨v,_,ta⟩ := cd_mul w ht ha
  have vm := op_seven_single w two three four five read odd perfect hp hm pm free pp ta
  have vp := am_compose w ta ap tb
  exact op_growth_three_scale w hp.1 hp.2.1 vm (aq_comm w vp (cd_axis w hp.1)) pm

#print axioms op_seven_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
