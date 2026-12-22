import AbcDirectLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f L t n s x y z p j a : X}

/-- For a prime power in the window, the full power divides one of
    the two consecutive counts. Its exponent is bounded by the period. -/
theorem abc_window_product_power (w : rw_marked Q e o f M D P)
    (per : AbcFoldPeriod Q e o L t) (Lt : Within Q e o L t)
    (hs : rc_count Q e o s) (sx : rpow_at Q e o s t x)
    (hy : rc_count Q e o y) (yx : IntrinsicSum Q e y x)
    (hp : CountPrime Q e o p) (pj : rpow_at Q e o p j a)
    (aL : Within Q e o a L) : CountDvd Q e o a x ∨ CountDvd Q e o a y := by
  rcases cd_decide w hp.1 hs with ps | miss
  · have hj := rpow_count pj
    obtain ⟨i,hi,ji⟩ := within_trans w (abc_prime_power_high w hp hj pj)
      (within_trans w aL Lt)
    obtain ⟨u,_,sj,_⟩ := rpow_total w (cd_axis w hs) hj
    obtain ⟨v,_,si,_⟩ := rpow_total w (cd_axis w hs) hi
    exact .inl (cd_trans w (abc_dvd_power w ps pj sj)
      ⟨v,abc_power_count w hs si,(rpow_add_iff w sj si ji).mp sx⟩)
  have ha := abc_power_count w hp.1 pj
  have na := abc_power_live w hp.1 hp.2.1 pj
  have cop : CountCoprime Q e o a s := by
    refine abc_direct_coprime w na ?_
    intro q hq qa qs
    have qp := abc_prime_of_power w hq hp.1 pj qa
    exact miss (cd_move w qs (am_rev (abc_prime_equal w hp hq qp)) am_refl)
  exact .inr (residue_gap_dvd w ha hy yx (residue_symm (per a s x ha na aL hs cop sx)))

/-- Every attained prime power of n divides the product, so the
    multiplicity order gives divisibility by n itself. -/
theorem abc_window_product (w : rw_marked Q e o f M D P)
    (per : AbcFoldPeriod Q e o L t) (Lt : Within Q e o L t)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (nL : Within Q e o n L)
    (hs : rc_count Q e o s) (sx : rpow_at Q e o s t x)
    (hy : rc_count Q e o y) (yx : IntrinsicSum Q e y x)
    (xy : am_mul Q e o x y z) : CountDvd Q e o n z := by
  rcases hs_row_cases w z o with zo | nz
  · exact cd_zero w hn zo
  have hx := abc_power_count w hs sx
  refine (multiplicity_order w hn nn (count_mul w hx hy xy) nz).mpr ?_
  intro p j k hp nj zk
  obtain ⟨a,pj,an'⟩ := (multiplicity_greatest w hp nj).1
  have aL := within_trans w (divisor_within w (abc_power_count w hp.1 pj) nn an') nL
  refine (multiplicity_power_test w hp zk pj).mp ?_
  rcases abc_window_product_power w per Lt hs sx hy yx hp pj aL with ax | ay
  · exact cd_trans w ax ⟨y,hy,xy⟩
  exact cd_trans w ay ⟨x,hx,aq_comm w xy (cd_axis w hy)⟩

#print axioms abc_window_product_power
#print axioms abc_window_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
