import AbcFaceOutside

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i j x y : X}

/-- At each step take a prime above the whole previous product.
    Its image is new, so the product remains its own radical. -/
theorem abc_many_primes (w : rw_marked Q e o f M D P) (hj : rc_count Q e o j) :
    ∃ a, rc_count Q e o a ∧ (¬ SameRow Q a o) ∧ AbcRadical Q e o a a ∧
      CountLength Q e o a j := by
  refine rc_induct hj (fun l => ∃ a, rc_count Q e o a ∧ (¬ SameRow Q a o) ∧
    AbcRadical Q e o a a ∧ CountLength Q e o a l) ?_ ?_
  · intro l lo
    refine ⟨e,count_one w,am_one_live w,⟨count_one w,?_⟩,tally_start am_refl lo⟩
    intro t ht
    exact ⟨fun et _ _ _ _ pe => cd_trans w pe et,fun _ => ⟨t,ht,am_one_left⟩⟩
  rintro l k _ ⟨a,ha,na,rad,len⟩ lk
  obtain ⟨p,hp,above⟩ := count_primes_unbounded w ha
  have cop := partner_coprime w hp ha na above
  have primeRad : AbcRadical Q e o p p := by
    refine ⟨hp.1,?_⟩
    intro t _
    exact ⟨fun pt _ _ _ _ qp => cd_trans w qp pt,
      fun all => all p hp.1 hp.2.1 ((count_image_prime w hp.1 hp.2.1).mp hp) (cd_self w hp.1)⟩
  obtain ⟨b,hb,ap⟩ := cd_mul w ha hp.1
  exact ⟨b,hb,aq_live w ap na hp.2.1,abc_radical_mul w ha na hp.1 hp.2.1 cop ap rad primeRad ap,
    tally_push w hp am_refl len (aq_comm w ap (cd_axis w hp.1)) lk⟩

/-- The length of a quotient gives the gap between the two lengths. -/
theorem abc_length_divides (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (xy : CountDvd Q e o x y)
    (xi : CountLength Q e o x i) (yj : CountLength Q e o y j) :
    Within Q e o i j := by
  obtain ⟨a,ha,xa⟩ := xy
  have na : ¬ SameRow Q a o := fun ao => (tally_input w yj).2
    (am_congr w xa (am_zero_right w (cd_axis w hx)) am_refl ao)
  obtain ⟨k,ak⟩ := tally_exists w (length_weight w) ha na
  obtain ⟨l,ik⟩ := (an_group w).reversible.toProbeSum.total i k
  have lj := tally_unique w (length_weight w) (tally_product w xi ak xa ik) yj
  exact ⟨k,tally_output w (length_weight w) ak,(ag_rows w am_refl am_refl lj).mp ik⟩

#print axioms abc_many_primes
#print axioms abc_length_divides
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
