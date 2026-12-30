import BPoReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P G : X → X → Prop}
variable {e o f a b c g h i j k n p q t u v A B : X}

/-- Advancing both prime readings adds the old first reading and
    the new second reading to their product. -/
theorem bin_mixed_change (w : rw_marked Q e o f M D P)
    (au : IntrinsicSum Q a e u) (bv : IntrinsicSum Q b e v)
    (ab : am_mul Q e o a b g) (uv : am_mul Q e o u v j)
    (av : IntrinsicSum Q a v c) : IntrinsicSum Q g c j := by
  have ra := ad_axis w ab
  obtain ⟨_,prod,_⟩ := am_total w ra v
  exact az_rotate w (ag_distrib w bv ab (am_one_right w ra) prod) av
    (ad_right w (an_group w) au prod am_one_left uv)

/-- At two distinct primes the second difference of the product is
    twice the unit, regardless of the initial signed readings. -/
theorem bin_mixed_data (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (one : G e e) (fac : BBFactors Q e o G)
    (two : IntrinsicSum Q e e n) (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (ne : ¬ SameRow Q p q) (pq : am_mul Q e o p q t)
    (first : G t g) (next : BODiv Q e o G t j) (last : BODiv Q e o (BODiv Q e o G) t k) :
    ∃ x y, IntrinsicSum Q g k x ∧ IntrinsicSum Q j j y ∧ IntrinsicSum Q y n x := by
  have plus := (an_group w).reversible.toProbeSum.total
  have src := bo_repeat_data w data
  have unit : BODiv Q e o G e e := bo_initial w (cd_self w (count_one w)) one
  have pass := bsp_factor_pass w data one fac
  have again := bsp_factor_pass w src unit pass
  have pow := rpow_one w (cd_axis w hp.1)
  have miss : ¬ CountDvd Q e o p q := fun hit => ne (bhc_prime w hp hq hit)
  obtain ⟨a,pa⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨b,qb⟩ := data.1 q hq.1 hq.2.1
  obtain ⟨u,au⟩ := plus a e
  obtain ⟨v,bv⟩ := plus b e
  obtain ⟨r,ur⟩ := plus u e
  obtain ⟨s,vs⟩ := plus v e
  have pu := bo_prime_step w data one hp pa au
  have qv := bo_prime_step w data one hq qb bv
  have ab := fac p e p q t a b g hp pow hq.1 miss pq pa qb first
  have uv := pass p e p q t u v j hp pow hq.1 miss pq pu qv next
  have rs := again p e p q t r s k hp pow hq.1 miss pq
    (bo_prime_step w src unit hp pu ur) (bo_prime_step w src unit hq qv vs) last
  obtain ⟨c,av⟩ := plus a v
  obtain ⟨d,us⟩ := plus u s
  have gc := bin_mixed_change w au bv ab uv av
  have jd := bin_mixed_change w ur vs uv rs us
  have cn := bp_grid w au vs us av two
  obtain ⟨x,gk⟩ := plus g k
  obtain ⟨y,jj⟩ := plus j j
  obtain ⟨_,gj⟩ := plus g j
  obtain ⟨_,gd⟩ := plus g d
  exact ⟨x,y,gk,jj,defect_assoc w jj (defect_assoc w gc cn gd)
    (az_rotate w (an_swap w gj) gd (defect_assoc w gj jd gk))⟩

/-- Apply the identity at any layer of the original coefficient.
    Either prime may have been omitted by the mask. -/
theorem bin_mixed (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (two : IntrinsicSum Q e e n) (hp : CountPrime Q e o p) (hq : CountPrime Q e o q)
    (ne : ¬ SameRow Q p q) (pq : am_mul Q e o p q t)
    (first : G t g) (next : BODiv Q e o G t j) (last : BODiv Q e o (BODiv Q e o G) t k) :
    ∃ x y, IntrinsicSum Q g k x ∧ IntrinsicSum Q j j y ∧ IntrinsicSum Q y n x :=
  bin_mixed_data w (bo_layer w (bu_reading w hA hB mask).1 path).2
    (bk_unit w (bu_start am_refl am_refl) path)
    (bsp_factor w hA hB ((bu_mask w hA hB).2 h mask).1 path) two hp hq ne pq first next last

#print axioms bin_mixed_change
#print axioms bin_mixed_data
#print axioms bin_mixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
