import OPClassSeven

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

/-- Eleven is immediately below 3·4. Its prime divisors miss
    two and three, hence reach five, so it cannot split. -/
theorem op_class_eleven_prime {F S I : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (seven : IntrinsicSum Q t l S) (eleven : IntrinsicSum Q S l I)
    (tl : am_mul Q e o t l x) : CountPrime Q e o I ∧ IntrinsicSum Q I e x := by
  have one := count_one w
  have hd := rc_succ one two
  have nd := roc_live w one two
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  have hs := op_seven_prime w two three four seven
  have hi := count_add w hs.1 hl eleven
  obtain ⟨n,_,dl⟩ := cd_mul w hd hl
  have se := bezout_translate w four (an_swap w seven) ((ri_double w two).mp dl)
  have nl := ad_right w (an_group w) three dl am_one_left tl
  have ie := bezout_translate w se (an_swap w eleven) (an_swap w nl)
  have ni : ¬ SameRow Q I o := fun io => hs.2.1
    (ro_proper w (roc_nonnegative w hs.1) (roc_nonnegative w hl)
      ((ag_rows w am_refl am_refl io).mp eleven)).1
  have ti := within_trans w (show Within Q e o t S from ⟨l,hl,seven⟩) ⟨l,hl,eleven⟩
  have ne : ¬ SameRow Q I e := fun eq =>
    read_no_back w ⟨d,hd,nd,an_swap w three⟩
      (within_trans w ti ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr eq⟩)
  have di : ¬ CountDvd Q e o d I := by
    intro hit
    have dx := cd_trans w (show CountDvd Q e o d l from ⟨d,hd,op_four w two three four⟩)
      ⟨t,ht.1,aq_comm w tl (cd_axis w hl)⟩
    obtain ⟨a,ha,da⟩ := cd_diff w hd one hit dx ie
    exact am_one_live w (rc_injective w two
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 (factor_one w hd ha da).1)
  have free : ¬ CountDvd Q e o t I := by
    intro hit
    obtain ⟨a,ha,ta⟩ := cd_diff w ht.1 one hit ⟨l,hl,tl⟩ ie
    exact ht.2.2.1 (factor_one w ht.1 ha ta).1
  refine ⟨op_low_prime w hi ni ne ht.1 tl ⟨e,one,am_one_live w,ie⟩ ?_,ie⟩
  intro q hq qi
  obtain ⟨tq,more⟩ := op_odd_prime_gap w two three (az_rotate w four two five) hq
    (fun dq => di (cd_trans w dq qi))
  have fq := more.resolve_left (fun eq => free (cd_move w qi eq am_refl))
  exact ⟨tq,within_trans w ⟨e,one,five⟩ fq⟩

/-- The half power at a factor 22 would be 3·7. -/
theorem op_class_eleven_product {S I E : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (seven : IntrinsicSum Q t l S)
    (eleven : IntrinsicSum Q S l I) (double : am_mul Q e o d I E)
    (ts : am_mul Q e o t S x) : IntrinsicSum Q x e E := by
  have hd := rc_succ (count_one w) two
  have hl := rc_succ (rc_succ hd three) four
  obtain ⟨n,_,dl⟩ := cd_mul w hd hl
  obtain ⟨y,_,ds⟩ := cd_mul w hd (op_seven_prime w two three four seven).1
  have se := bezout_translate w four (an_swap w seven) ((ri_double w two).mp dl)
  exact bezout_translate w se (ad_right w (an_group w) three ds am_one_left ts)
    (ag_distrib w eleven ds dl double)

#print axioms op_class_eleven_prime
#print axioms op_class_eleven_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
