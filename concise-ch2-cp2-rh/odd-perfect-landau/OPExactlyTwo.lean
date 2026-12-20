import OPSecondContributor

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

/-- A prime of class one modulo three differs from both two and three. -/
theorem op_class_exclusions (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (hp : CountPrime Q e o p) (pe : CongruentCount Q e o t p e) :
    (¬ CountDvd Q e o d p) ∧ ¬ SameRow Q t p := by
  have ht := count_prime_three w two three
  have miss : ¬ CountDvd Q e o t e := by
    rintro ⟨x,hx,tx⟩
    exact ht.2.2.1 (factor_one w ht.1 hx tx).1
  refine ⟨?_,fun eq => miss (residue_dvd_transport w ht.1 pe
    (cd_move w (cd_self w ht.1) am_refl eq))⟩
  rintro ⟨v,hv,dv⟩
  have pd := count_prime_even w hp two hv (ad_right w (an_group w) two am_one_left am_one_left dv)
  have de := residue_trans w ht.1 (residue_symm (residue_of_row w ht.1 ht.2.1 hp.1 pd)) pe
  exact miss (residue_gap_dvd w ht.1 (count_one w) two (residue_symm de))

/-- Two different squares of class one already use both threes.
    A third one would force twenty-seven to divide the same sum. -/
theorem op_only_two (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (profile : OPShortPowers Q e o n d t q)
    (left : OPContributor Q e o n t q a) (right : OPContributor Q e o n t q b)
    (ab : ¬ SameRow Q a b) (third : OPContributor Q e o n t q p) :
    SameRow Q p a ∨ SameRow Q p b := by
  rcases hs_row_cases w p a with pa|pa
  · exact .inl pa
  right
  apply (hs_row_cases w p b).resolve_right
  intro pb
  have ht := count_prime_three w two three
  have ttally := profile.2.2.2.1
  have tn := (multiplicity_support w ht ttally).mpr (roc_live w (count_one w) two)
  have ot : ¬ CountDvd Q e o d t := fun dt => odd (cd_trans w dt tn)
  obtain ⟨x,hx,tt⟩ := cd_mul w ht.1 ht.1
  obtain ⟨y,_,xt⟩ := cd_mul w hx ht.1
  exact op_two_limit w two three perfect ht ot ttally tt xt
    (op_supply_triple w read (op_contributes w two three profile left)
      (op_contributes w two three profile right) (op_contributes w two three profile third)
      ab (fun eq => pa (am_rev eq)) (fun eq => pb (am_rev eq)) tt xt)

/-- A prime of exponent one cannot receive two contributions. -/
theorem op_one_source (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (perfect : IntrinsicSum Q n n s) (hq : CountPrime Q e o q)
    (tq : CountMultiplicity Q e o q n e)
    (first : OPSupply Q e o n p q) (last : OPSupply Q e o n b q) :
    SameRow Q p b := by
  apply (hs_row_cases w p b).resolve_right
  intro pb
  have qn := (multiplicity_support w hq tq).mpr (am_one_live w)
  obtain ⟨x,_,qq⟩ := cd_mul w hq.1 hq.1
  exact op_one_limit w two perfect hq (fun dq => odd (cd_trans w dq qn)) tq qq
    (op_supply_pair w read first last pb qq)

#print axioms op_class_exclusions
#print axioms op_only_two
#print axioms op_one_source
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
