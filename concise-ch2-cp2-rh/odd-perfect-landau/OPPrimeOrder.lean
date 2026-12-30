import OPExcess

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

/-- The quotient of an odd prime by two is positive. Removing one step
    leaves the gap above three, and a second step gives the gap above five. -/
theorem op_odd_prime_gap (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (five : IntrinsicSum Q t d l)
    (hp : CountPrime Q e o p) (odd : ¬ CountDvd Q e o d p) :
    Within Q e o t p ∧ (SameRow Q p t ∨ Within Q e o l p) := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have ed : Smaller Q e o e d := ⟨e,count_one w,am_one_live w,two⟩
  obtain ⟨k,x,hk,dk,xe⟩ := (count_class_quotient w hd nd (count_one w) ed).mp
    (op_odd w two hp.1 odd)
  have nk : ¬ SameRow Q k o := by
    intro ko
    have xo := (am_zero w dk).mpr (.inr ko)
    exact hp.2.2.1 (am_rev ((rc_add_zero w xo).mp (an_swap w xe)))
  obtain ⟨a,ha,ak⟩ := (rc_cases hk).resolve_left nk
  obtain ⟨y,hy,da⟩ := cd_mul w hd ha
  have de := am_one_right w (cd_axis w hd)
  have yt := az_rotate w (ag_distrib w ak da de dk) three xe
  refine ⟨⟨y,hy,an_swap w yt⟩,?_⟩
  rcases rc_cases ha with ao|⟨b,hb,ba⟩
  · have yo := (am_zero w da).mpr (.inr ao)
    exact .inl (am_rev ((rc_add_zero w yo).mp (an_swap w yt)))
  obtain ⟨z,hz,db⟩ := cd_mul w hd hb
  have zl := az_rotate w (ag_distrib w ba db de da) (an_swap w five) yt
  exact .inr ⟨z,hz,an_swap w zl⟩

/-- Two distinct odd prime rows cannot both occupy the first possible row. -/
theorem op_prime_order (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (five : IntrinsicSum Q t d l)
    (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (oddp : ¬ CountDvd Q e o d p) (oddq : ¬ CountDvd Q e o d q)
    (diff : ¬ SameRow Q p q) :
    (Within Q e o t p ∧ Within Q e o l q) ∨ (Within Q e o t q ∧ Within Q e o l p) := by
  obtain ⟨tp,first⟩ := op_odd_prime_gap w two three five hp oddp
  obtain ⟨tq,second⟩ := op_odd_prime_gap w two three five hq oddq
  rcases first with pt|lp
  · exact .inl ⟨tp,second.resolve_left (fun qt => diff (am_trans pt (am_rev qt)))⟩
  exact .inr ⟨tq,lp⟩

#print axioms op_odd_prime_gap
#print axioms op_prime_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
