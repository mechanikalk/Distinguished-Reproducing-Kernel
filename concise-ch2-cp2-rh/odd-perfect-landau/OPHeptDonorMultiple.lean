import OPHeptDonorShift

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
variable {F S T J : X}

/-- If the shift is divisible by two and three then its translate
    by a prime at least seven misses both. -/
theorem op_hept_shift_free (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l T)
    (hq : CountPrime Q e o q) (low : Within Q e o T q)
    (dk : CountDvd Q e o d k) (tk : CountDvd Q e o t k) (qk : IntrinsicSum Q q k g) :
    (¬ CountDvd Q e o d g) ∧ ¬ CountDvd Q e o t g := by
  have hd := rc_succ (count_one w) two
  have ht := count_prime_three w two three
  have tq := (op_bound w hq.1 ht.1).resolve_left
    (fun qt => read_no_back w ⟨l,rc_succ ht.1 four,roc_live w ht.1 four,seven⟩
      (within_trans w low qt))
  have dq := op_limit_strict w hd hq.1 ⟨e,count_one w,three⟩ tq
  constructor
  · intro dg
    obtain ⟨a,ha,da⟩ := cd_diff w hd hq.1 dk dg (an_swap w qk)
    have qd := count_prime_even w hq two ha (ad_right w (an_group w) two am_one_left am_one_left da)
    exact read_no_back w dq ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr qd⟩
  intro tg
  exact op_distinct_free w hq ht
    (fun qt => read_no_back w tq ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr qt⟩)
    (cd_diff w ht.1 hq.1 tk tg (an_swap w qk))

/-- A positive multiple of r below five copies of r that misses
    both two and three must be exactly r. -/
theorem op_hept_shift_unit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (five : IntrinsicSum Q t d F)
    (hr : CountPrime Q e o r)
    (od : ¬ CountDvd Q e o d g) (ot : ¬ CountDvd Q e o t g)
    (rg : CountDvd Q e o r g) (fr : am_mul Q e o F r c) (gc : Smaller Q e o g c) :
    SameRow Q g r := by
  obtain ⟨u,hu,ru⟩ := rg
  rcases hs_row_cases w u e with ue|ne
  · exact am_congr w ru (am_one_right w (cd_axis w hr.1)) am_refl ue
  have hd := rc_succ (count_one w) two
  have nu : ¬ SameRow Q u o := fun uo => od (cd_zero w hd ((am_zero w ru).mpr (.inr uo)))
  obtain ⟨p,hp,pu⟩ := count_prime_factor w hu nu ne
  have ur := aq_comm w ru (cd_axis w hu)
  have pg := cd_trans w pu (show CountDvd Q e o u g from ⟨r,hr.1,ur⟩)
  have op' : ¬ CountDvd Q e o d p := fun dp => od (cd_trans w dp pg)
  have fp := (op_odd_prime_gap w two three five hp op').2.resolve_left
    (fun pt => ot (cd_move w pg pt am_refl))
  have fu := within_trans w fp (divisor_within w hp.1 nu pu)
  exact (read_no_back w gc (op_within_mul w hr.1 fu
    (aq_comm w fr (cd_axis w hr.1)) ru)).elim

#print axioms op_hept_shift_free
#print axioms op_hept_shift_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
