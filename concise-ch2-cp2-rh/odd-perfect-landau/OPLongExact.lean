import OPScaleWitness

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

/-- Every exact exponent is four or at least six. -/
theorem op_exact_range (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (six : IntrinsicSum Q t t i) (hr : CountPrime Q e o r)
    (odd : ¬ CountDvd Q e o d x) (ord : ¬ CountDvd Q e o d r)
    (pair : OPTwoDonors Q e o r x) (hq : CountPrime Q e o q) (qx : CountDvd Q e o q x)
    (full : rpow_at Q e o q j y) (power : DivisorRead Q e o y h b)
    (br : SameRow Q b r) : SameRow Q j l ∨ Within Q e o i j := by
  have oq : ¬ CountDvd Q e o d q := fun dq => odd (cd_trans w dq qx)
  obtain ⟨a,_,ha,na,da,_⟩ := op_exact_half w two hr ord hq oq full power br
  exact op_length_six w two three four six ha na da
    (op_exact_no_two w two hr odd pair hq qx full power br)

/-- A pair of distinct exact bases cannot both have exponent
    four, so one supplies a sum with at least seven terms. -/
theorem op_long_exact (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (six : IntrinsicSum Q t t i) (hr : CountPrime Q e o r)
    (odd : ¬ CountDvd Q e o d x) (ord : ¬ CountDvd Q e o d r)
    (pair : OPTwoDonors Q e o r x) :
    ∃ q j y h b, CountPrime Q e o q ∧ CountDvd Q e o q x ∧
      rpow_at Q e o q j y ∧ DivisorRead Q e o y h b ∧ SameRow Q b r ∧ Within Q e o i j := by
  obtain ⟨q,p,⟨hq,qx,j,y,h,b,_,full,power,br⟩,⟨hp,px,k,z,c,a,_,other,scan,ar⟩,diff⟩ := id pair
  rcases op_exact_range w two three four six hr odd ord pair hq qx full power br with jl|ij
  · rcases op_exact_range w two three four six hr odd ord pair hp px other scan ar with kl|ik
    · have nj : ¬ SameRow Q j o := fun jo => roc_live w
        (rc_succ (rc_succ (count_one w) two) three) four (am_trans (am_rev jl) jo)
      exact (diff (op_exact_base w hq hp nj full other power scan
        (am_trans jl (am_rev kl)) (am_trans br (am_rev ar)))).elim
    exact ⟨p,k,z,c,a,hp,px,other,scan,ar,ik⟩
  exact ⟨q,j,y,h,b,hq,qx,full,power,br,ij⟩

/-- Compare the longer exact sum to the sum at the sixth
    power of three, first in base and then in exponent. -/
theorem op_cycle_floor (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (six : IntrinsicSum Q t t i) (hr : CountPrime Q e o r)
    (odd : ¬ CountDvd Q e o d x) (ord : ¬ CountDvd Q e o d r)
    (pair : OPTwoDonors Q e o r x)
    (sixth : rpow_at Q e o t i v) (base : DivisorRead Q e o v c a) : Within Q e o a r := by
  obtain ⟨q,j,y,h,b,hq,qx,full,power,br,ij⟩ := op_long_exact w two three four six hr odd ord pair
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨g,td⟩ := plus t d
  have tq := (op_odd_prime_gap w two three td hq (fun dq => odd (cd_trans w dq qx))).1
  obtain ⟨z,_,q6,_⟩ := rpow_total w (cd_axis w hq.1) (rpow_count sixth)
  obtain ⟨hz,nz⟩ := tally_input w ((multiplicity_power w hq q6 q).1 am_refl)
  obtain ⟨p,u,scan,_⟩ := divisor_read_exists w hz nz
  have au := (op_exact_monotone w (count_prime_three w two three) hq tq sixth q6 base scan).1
  exact within_trans w au (within_trans w (op_scan_longer w hq q6 full scan power ij)
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr br⟩)

#print axioms op_exact_range
#print axioms op_long_exact
#print axioms op_cycle_floor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
