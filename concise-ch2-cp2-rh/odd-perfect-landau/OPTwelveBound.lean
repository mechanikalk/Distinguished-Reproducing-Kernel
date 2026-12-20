import OPPeriodThree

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

/-- Every prime in the two unit classes has predecessor divisible
    by twelve. In particular that prime is larger than twelve. -/
theorem op_twelve_bound (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (twelve : am_mul Q e o t l g) (hp : CountPrime Q e o p)
    (pt : CongruentCount Q e o t p e) (pl : CongruentCount Q e o l p e) :
    Smaller Q e o g p := by
  have ht := count_prime_three w two three
  have hl := rc_succ ht.1 four
  obtain ⟨i,hi,ie⟩ := (rc_cases hp.1).resolve_left hp.2.1
  have ni : ¬ SameRow Q i o := fun io => hp.2.2.1 (am_rev ((rc_add_zero w io).mp (an_swap w ie)))
  have ti := residue_gap_dvd w ht.1 hi (an_swap w ie) (residue_symm pt)
  have li := residue_gap_dvd w hl hi (an_swap w ie) (residue_symm pl)
  have cop : CountCoprime Q e o t l := by
    intro r hr rt rl
    obtain ⟨v,hv,rv⟩ := cd_diff w hr (count_one w) rt rl four
    exact (factor_one w hr hv rv).1
  obtain ⟨u,hu,gu⟩ := divisor_within w (count_mul w ht.1 hl twelve) ni
    (crt_product_dvd w ht.1 hl twelve cop ti li)
  obtain ⟨z,ue⟩ := (an_group w).reversible.toProbeSum.total u e
  exact ⟨z,rc_succ hu ue,roc_live w hu ue,az_rotate w gu ue ie⟩

#print axioms op_twelve_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
