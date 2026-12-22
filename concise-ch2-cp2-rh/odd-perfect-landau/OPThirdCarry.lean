import OPThirdSize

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

/-- A higher power would force z=3^a. Primality of z then
    contradicts the presence of a second factor of three. -/
theorem op_third_carry (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (tt : am_mul Q e o t t n) (hr : CountPrime Q e o r) (big : Smaller Q e o n r)
    (hz : CountPrime Q e o z) (zz : am_mul Q e o z z y)
    (read : DivisorRead Q e o y i b) (ra : rpow_at Q e o r a b)
    (rg : rpow_at Q e o r g u) (ru : IntrinsicSum Q r u c)
    (cd' : CongruentCount Q e o z c d) : SameRow Q b r := by
  apply (hs_row_cases w b r).resolve_right
  intro diff
  have miss := op_third_miss w two hr hz zz read ra diff
  have square := rpow_succ (rpow_one w (cd_axis w hz.1)) two zz
  obtain ⟨s,l,ze,zs,le⟩ := op_square_terms w two hz square read am_refl
  have hs := rc_succ hz.1 ze
  have be := residue_symm (residue_add_multiple w (count_one w) hz.1 hz.2.1 hs zs
    (an_swap w le))
  have na : ¬ SameRow Q a o := by
    intro ao
    have eq := (rpow_zero_iff w (cd_axis w hr.1) ao).mp ra
    exact aq_live w zs hz.2.1 (roc_live w hz.1 ze) (rc_injective w le
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1 eq)
  have ht := count_prime_three w two three
  obtain ⟨h,_,ta,_⟩ := rpow_total w (cd_axis w ht.1) (rpow_count ra)
  have hz' := op_third_size w two ht.1 tt hr big hz zz read ra na ta
  have zh := op_carry_bound w two three hr.1 hr.2.1 hz rg ru cd' na ra be ta miss
  have tz := rpow_move w ta am_refl am_refl (count_bound_antisymm w hz' zh)
  obtain ⟨j,hj,je⟩ := (rc_cases (rpow_count ra)).resolve_left na
  obtain ⟨v,_,tj,_⟩ := rpow_total w (cd_axis w ht.1) hj
  have tv := ((multiplicity_power w ht tj t).1 am_refl)
  have ve := (hz.2.2.2 t v ht.1 (tally_input w tv).1 ((rpow_step w tj je).mp tz)).resolve_left
    ht.2.2.1
  have ae := am_rev ((rc_add_zero w (tally_unit w tv ve)).mp (an_swap w je))
  exact diff (rpow_congr w ra (rpow_one w (cd_axis w hr.1)) am_refl ae)

#print axioms op_third_carry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
