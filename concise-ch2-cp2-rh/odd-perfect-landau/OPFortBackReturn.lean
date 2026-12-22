import OPFortBackRest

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

/-- Seven divides the square remainder. Each prime in that
    remainder returns at odd length since seven is below nine.
    Comparing m = 7B and m = yr transfers the return to y. -/
theorem op_fort_back {F S : X} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : IntrinsicSum Q t e l) (five : IntrinsicSum Q l e F)
    (seven : IntrinsicSum Q t l S) (pd : CountPrime Q e o d)
    (hp : CountPrime Q e o p) (pt : ¬ CountDvd Q e o p S)
    (pow : rpow_at Q e o p k a) (first : DivisorRead Q e o a h b)
    (ta : am_mul Q e o S a n) (tb : am_mul Q e o S b m)
    (base : DivisorRead Q e o r c v) (or' : ¬ CountDvd Q e o d r)
    (ov : ¬ CountDvd Q e o d v) (vn : CountDvd Q e o v n)
    (hs : CountPrime Q e o s) (sl : CongruentCount Q e o l s e)
    (full : rpow_at Q e o s j y) (yr : am_mul Q e o y r m) :
    OPFreePeriod Q e o d p y ∧ CountDvd Q e o S r := by
  have hS := op_seven_prime w two three four seven
  have ht := rc_succ pd.1 three
  have hb := (count_read_counts w first.2).2.2
  have hy := op_period_power_count w hs.1 full
  have hr := (count_read_counts w base.2).1
  have st := op_fort_back_class w two three four seven hs sl
  have no := (multiplicity_power w hs full S).2 st
  have sr := (count_euclid w hS hy hr yr ⟨b,hb,tb⟩).resolve_left
    (fun hit => (multiplicity_support w hS no).mp hit am_refl)
  obtain ⟨N,_,tt⟩ := cd_mul w ht ht
  have sn : Within Q e o S N := ⟨d,pd.1,bezout_translate w (az_rotate w four two five)
    (an_swap w seven) (an_swap w (op_deca_back_nine w two three four five tt))⟩
  have all : ∀ q, CountPrime Q e o q → CountDvd Q e o q r → OPFreePeriod Q e o d p q := by
    intro q hq qr
    obtain ⟨i,x,m',h',g,j',z,ti,qi,_,_,power,rest,_,gz⟩ := op_split_read w hq base
    have gv : CountDvd Q e o g v := ⟨z,(count_read_counts w rest.2).2.2,gz⟩
    exact op_fort_back_block w two three four five tt hS sn hp pt pow ta hq
      (fun dq => or' (cd_trans w dq qr)) qi ((multiplicity_support w hq ti).mp qr)
      power (fun dg => ov (cd_trans w dg gv)) (cd_trans w gv vn)
  have de : ¬ CountDvd Q e o d e := by
    rintro ⟨u,hu,du⟩
    exact pd.2.2.1 (factor_one w pd.1 hu du).1
  have whole := op_period_pair w pd hp.1 hp.2.1 tb (all S hS sr)
    ⟨e,b,de,rpow_one w (cd_axis w hb),op_hex_first w hp pow first⟩
  have rest := op_fort_back_rest w pd hp hr base.1 all
  exact ⟨op_mixed_free_div w pd hp.1 hp.2.1 hy (aq_comm w yr (cd_axis w hr)) rest whole,sr⟩

#print axioms op_fort_back
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
