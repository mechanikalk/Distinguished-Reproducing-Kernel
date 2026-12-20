import AbcSmooth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d t h b c r : X}

/-- The two primes of 1 + 8 = 9 give radical 6, strictly below 9. -/
theorem abc_smooth_nine (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (four : am_mul Q e o d d h) (eight : am_mul Q e o d h b)
    (nine : am_mul Q e o t t c) (six : am_mul Q e o d t r) :
    ∃ n, AbcPoint Q e o e b c n r ∧ CountLength Q e o r d ∧ Smaller Q e o r c := by
  have pd := abc_leg_two_prime w two
  have pt := count_prime_three w two three
  have dh := rpow_succ (rpow_one w (cd_axis w pd.1)) two four
  have db := rpow_succ dh three eight
  have tc := rpow_succ (rpow_one w (cd_axis w pt.1)) two nine
  have hb := abc_power_count w pd.1 db
  have nb := abc_power_live w pd.1 pd.2.1 db
  have hc := abc_power_count w pt.1 tc
  have nc := abc_power_live w pt.1 pt.2.1 tc
  have eb := abc_odd_start w two three four eight nine
  have cop : CountCoprime Q e o e b := by
    rintro p hp ⟨y,hy,py⟩ _
    exact (factor_one w hp hy py).1
  have power {p i x : X} (hp : CountPrime Q e o p) (pi : rpow_at Q e o p i x)
      (px : CountDvd Q e o p x) : AbcRadical Q e o x p := by
    refine ⟨hp.1,fun _ _ => ⟨?_,fun all =>
      all p hp.1 hp.2.1 ((count_image_prime w hp.1 hp.2.1).mp hp) px⟩⟩
    intro py q hq nq cover qx
    have prime := (count_image_prime w hq nq).mpr cover
    exact cd_trans w (abc_prime_of_power w prime hp.1 pi qx) py
  obtain ⟨n,_,bc⟩ := cd_mul w hb hc
  have rad := abc_radical_mul w hb nb hc nc (abc_support_coprime w (count_one w) hb eb cop).2
    bc (power pd db ⟨h,abc_power_count w pd.1 dh,eight⟩) (power pt tc ⟨t,pt.1,nine⟩) six
  exact ⟨n,⟨count_one w,hb,am_one_live w,nb,cop,eb,⟨b,am_one_left,bc⟩,rad⟩,
    tally_product w ((length_prime w).mpr pd) ((length_prime w).mpr pt) six two,
    ⟨t,pt.1,pt.2.1,ad_right w (an_group w) three six am_one_left nine⟩⟩

#print axioms abc_smooth_nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
