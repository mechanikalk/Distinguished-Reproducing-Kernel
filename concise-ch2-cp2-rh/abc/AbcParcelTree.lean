import AbcParcelFork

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

variable {H W K E B : X}

/-- The length of the support and the exponent in the ceiling supply
    one joint descent. No bound on any input multiplicity is used. -/
theorem abc_parcel_tree (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hB : rc_count Q e o B) (nB : ¬ SameRow Q B o)
    (BE : IntrinsicSum Q B e E) (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (len : CountLength Q e o s t) (tm : IntrinsicSum Q t m n)
    (Bt : rpow_at Q e o B t W) (Em : rpow_at Q e o E m H)
    (dn : rpow_at Q e o d n K) : AbcParcelCover Q e o s H W K := by
  have hd := rc_succ (count_one w) two
  have nd := roc_live w (count_one w) two
  have hE := rc_succ hB BE
  have plus := (an_group w).reversible.toProbeSum.total
  refine row_count_descent w (fun n => ∀ s t m H W K, rc_count Q e o s →
    (¬ SameRow Q s o) → CountLength Q e o s t → IntrinsicSum Q t m n →
    rpow_at Q e o B t W → rpow_at Q e o E m H →
    rpow_at Q e o d n K → AbcParcelCover Q e o s H W K)
    ?_ (rpow_count dn) s t m H W K hs ns len tm Bt Em dn
  intro N _ ih r l g Y R L hr nr len' lg Bl Eg dN
  have edge := abc_parcel_unit w (s := r) (H := Y) (abc_power_count w hd dN)
    (abc_power_live w hd nd dN) (abc_power_count w hB Bl) (abc_power_live w hB nB Bl)
  rcases hs_row_cases w r e with re|ne
  · exact edge (.inl re)
  rcases rc_cases (rpow_count Eg) with go|⟨j,hj,jg⟩
  · exact edge (.inr ((rpow_zero_iff w (cd_axis w hE) go).mp Eg))
  obtain ⟨p,hp,a,ha,pa⟩ := count_prime_factor w hr nr ne
  have na : ¬ SameRow Q a o := fun ao => nr ((am_zero w pa).mpr (.inr ao))
  obtain ⟨i,q,prev,qe,iq⟩ := tally_strip w (length_weight w) len' hp ha pa
  have il := (ag_rows w am_refl qe am_refl).mp iq
  have hi := tally_output w (length_weight w) prev
  obtain ⟨k,ig⟩ := plus i g
  have kN := (rc_add_step w il (an_swap w ig)).mp (an_swap w lg)
  have hk := count_add w hi (rpow_count Eg) ig
  obtain ⟨u,lu⟩ := plus l j
  have lk := (ag_rows w am_refl am_refl (rc_injective w ((rc_add_step w jg lu).mp lg) kN
    am_refl)).mp lu
  obtain ⟨U,Bi,hU,_⟩ := abc_power w hB nB hi
  obtain ⟨V,Ej,hV,_⟩ := abc_power w hE (roc_live w hB BE) hj
  obtain ⟨J,dk,hJ,_⟩ := abc_power w hd nd hk
  have smaller := ih k hk ⟨e,count_one w,am_one_live w,kN⟩
  exact abc_parcel_fork w two hB nB BE hp ha pa hU ((rpow_step w Bi il).mp Bl)
    hV ((rpow_step w Ej jg).mp Eg) hJ ((rpow_step w dk kN).mp dN)
    (smaller a i g Y U J ha na prev ig Bi Eg dk)
    (smaller r l j V R J hr nr len' lk Bl Ej dk)

#print axioms abc_parcel_tree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
