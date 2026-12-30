import OPMixedSingleCube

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

variable {l' : X}

/-- Every prime divisor p of an odd perfect n satisfies 5p³ < 3n. -/
theorem op_mixed_cube (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q t d l')
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hp : CountPrime Q e o p) (pn : CountDvd Q e o p n)
    (pp : am_mul Q e o p p a) (ap : am_mul Q e o a p b)
    (fb : am_mul Q e o l' b j) (tn : am_mul Q e o t n z) :
    Smaller Q e o j z := by
  have hn := (count_read_counts w read.2).1
  have ha := count_mul w hp.1 hp.1 pp
  have hb := count_mul w ha hp.1 ap
  have hd := rc_succ (count_one w) two
  have ht := rc_succ hd three
  have hf := count_add w ht hd five
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp pn)
  obtain ⟨m,hm,pm⟩ := id pn
  rcases cd_decide w hp.1 hm with ⟨k,hk,pk⟩|free
  · have pow := rpow_succ (rpow_one w (cd_axis w hp.1)) two pp
    have an : CountDvd Q e o a n := ⟨k,hk,am_compose w pp pk pm⟩
    obtain ⟨h,hh,aa⟩ := cd_mul w ha ha
    have drop := op_power_square_limit w two three four read odd perfect hp pow an aa
    obtain ⟨i,_,th⟩ := cd_mul w ht hh
    have iz := op_growth_three_scale w ht (roc_live w hd three) drop th tn
    obtain ⟨q,_,td⟩ := cd_mul w ht hd
    obtain ⟨u,_,tp⟩ := cd_mul w ht hp.1
    have dt : Within Q e o d t := ⟨e,count_one w,three⟩
    have dp := within_trans w dt (op_odd_prime_gap w two three five hp op').1
    have fq := (op_shift w five ((ri_double w two).mp (aq_comm w td (cd_axis w hd)))).mpr dt
    have fu := within_trans w fq (op_within_mul w ht dp td tp)
    have ub := am_compose w tp (aq_comm w (am_compose w ap pp aa) (cd_axis w hp.1)) th
    exact (op_bound w (count_mul w ht hn tn) (count_mul w hf hb fb)).resolve_left fun zj =>
      read_no_back w iz (within_trans w zj
        (op_within_mul w hb fu (aq_comm w fb (cd_axis w hb)) (aq_comm w ub (cd_axis w hb))))
  obtain ⟨v,_,fa⟩ := cd_mul w hf ha
  obtain ⟨x,_,tm⟩ := cd_mul w ht hm
  have vx := op_mixed_single_cube w two three four five read odd perfect hp hm pm free pp fa tm
  have vp := am_compose w fa ap fb
  have xp := am_compose w tm (aq_comm w pm (cd_axis w hm)) tn
  exact op_growth_three_scale w hp.1 hp.2.1 vx (aq_comm w vp (cd_axis w hp.1))
    (aq_comm w xp (cd_axis w hp.1))

#print axioms op_mixed_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
