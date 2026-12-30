import AbcWindowLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f m b n r : X}

/-- The common divisibility test through m is precisely the radical
    test for the prefix product. Thus b has no repeated prime. -/
theorem abc_band_base_cap (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (base : AbcFoldBase Q e o m b) :
    (¬ SameRow Q b o) ∧ AbcCap Q e o b e := by
  obtain ⟨F,hF,nF,cut⟩ := abc_fold_prefix w hm
  have rad : AbcRadical Q e o F b := by
    refine ⟨base.1,?_⟩
    intro j hj
    constructor
    · intro bj p hp np cover pF
      have prime := (count_image_prime w hp np).mpr cover
      exact (base.2 j hj).mp bj p prime ((cut p prime).mp pF)
    intro hits
    exact (base.2 j hj).mpr fun p hp pm =>
      hits p hp.1 hp.2.1 ((count_image_prime w hp.1 hp.2.1).mp hp) ((cut p hp).mpr pm)
  exact ⟨((abc_radical_iff w hF nF).mp rad).2.1,abc_radical_single w hF nF rad⟩

/-- When b contains the radical of n, their gcd is that radical.
    The gcd inherits the multiplicity cap from b, so it divides
    the radical of n as well as containing it. -/
theorem abc_band_gcd (w : rw_marked Q e o f M D P)
    (hm : rc_count Q e o m) (base : AbcFoldBase Q e o m b)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (rad : AbcRadical Q e o n r) (rb : CountDvd Q e o r b) :
    CountGCD Q e o b n r := by
  obtain ⟨nb,one⟩ := abc_band_base_cap w hm base
  obtain ⟨g,gcd⟩ := count_gcd w base.1 hn
  have rn := (rad.2 n hn).mpr (fun _ _ _ _ hit => hit)
  have rg := count_greatest w gcd rad.1 rb rn
  have ng : ¬ SameRow Q g o := by
    obtain ⟨_,_,gt⟩ := gcd.2.2.1
    exact fun go => nn ((am_zero w gt).mpr (.inl go))
  have cap : AbcCap Q e o g e := by
    intro p j hp tj
    obtain ⟨k,tk⟩ := tally_exists w (hit_weight w p) base.1 nb
    exact within_trans w (multiplicity_forward w gcd.2.1 p j k hp tj tk) (one p k hp tk)
  obtain ⟨a,ga⟩ := abc_radical_exists w gcd.1 ng
  have gr := (abc_groups_cap_test w gcd.1 ng ga cap r r rad.1 (rpow_one w (cd_axis w rad.1))).mpr
    (abc_divisor_radical w gcd.2.2.1 ga rad)
  have same := cd_antisymm w rg gr
  refine ⟨rad.1,rb,rn,?_⟩
  intro c k x y z hc hk kb kn kr cx cy
  exact gcd.2.2.2 c k x y z hc hk kb kn (am_move w kr am_refl same am_refl) cx cy

#print axioms abc_band_base_cap
#print axioms abc_band_gcd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
