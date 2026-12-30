import OPLooseCount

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

/-- The class four modulo five supplies arbitrarily large primes
    whose unique lower root fails the exact division. -/
theorem op_lower_miss (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (five : IntrinsicSum Q l e i) (hm : rc_count Q e o m) :
    ∃ p g q y c s j, CountPrime Q e o p ∧ Smaller Q e o m p ∧
      (¬ CountDvd Q e o d p) ∧ TurnRoot Q e o p ∧ CongruentCount Q e o i p l ∧
      IntrinsicSum Q p d g ∧ am_mul Q e o p p q ∧ rc_count Q e o y ∧
      am_mul Q e o y y c ∧ IntrinsicSum Q c e s ∧ CountDvd Q e o q s ∧
      IntrinsicSum Q y y j ∧ Smaller Q e o j q ∧ ¬ CountDvd Q e o g y := by
  have plus := (an_group w).reversible.toProbeSum.total
  have hd := rc_succ (count_one w) two
  obtain ⟨k,md⟩ := plus m d
  obtain ⟨p,hp,kp,pl,root⟩ := op_five_outside w two three four five (count_add w hm hd md)
  have mp := (op_bound w hp.1 hm).resolve_left
    (fun pm => read_no_back w kp (within_trans w pm ⟨d,hd,md⟩))
  have odd : ¬ CountDvd Q e o d p := by
    rintro ⟨v,hv,dv⟩
    have eq := count_prime_even w hp two hv
      (ad_right w (an_group w) two am_one_left am_one_left dv)
    exact read_no_back w kp ⟨m,hm,(ag_rows w (am_rev eq) am_refl am_refl).mp (an_swap w md)⟩
  obtain ⟨g,pd⟩ := plus p d
  obtain ⟨q,_,pp⟩ := cd_mul w hp.1 hp.1
  obtain ⟨y,c,s,j,hy,_,yy,ce,qs,dy,jq,_,test⟩ := op_lower_test w two hp odd root pd pp
  refine ⟨p,g,q,y,c,s,j,hp,mp,odd,root,pl,pd,pp,hy,yy,ce,qs,dy,jq,?_⟩
  intro gy
  obtain ⟨x,a,hx,_,_,xx,ae⟩ := test.mp gy
  exact op_five_nonunit w two three four five hx xx ae pl
    (am_one_right w (cd_axis w hp.1)) am_refl

#print axioms op_lower_miss
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
