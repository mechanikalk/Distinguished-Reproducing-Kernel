import OPDonor

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- The divisor sum at a prime power, multiplied by the predecessor
    of the prime, falls one step short of the next power. At each
    step the two products share a summand and differ by p versus m. -/
theorem op_geometric (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (pow : rpow_at Q e o p k a) (power : DivisorRead Q e o a h b)
    (pe : IntrinsicSum Q m e p) (pa : am_mul Q e o p a z) (mb : am_mul Q e o m b u) :
    IntrinsicSum Q u e z := by
  have unit := (readings_unit w).1
  have free : ¬ CountDvd Q e o p e := by
    rintro ⟨v,hv,pv⟩
    exact hp.2.2.1 (factor_one w hp.1 hv pv).1
  have rp := cd_axis w hp.1
  have rm := ad_axis w mb
  obtain ⟨g,pm,_⟩ := am_total w rp m
  refine rpow_induct pow (fun _ x => ∀ c s t v, DivisorRead Q e o x c s →
    am_mul Q e o p x t → am_mul Q e o m s v → IntrinsicSum Q v e t)
    ?_ ?_ h b z u power pa mb
  · intro _ _ _ xe _ _ _ _ first px ms
    have se := (divisor_read_unique w first unit xe).2
    have vm := am_congr w ms (am_one_right w rm) am_refl se
    have tp := am_congr w px (am_one_right w rp) am_refl xe
    exact (ag_rows w vm am_refl tp).mpr pe
  intro i j x y px ih ij py _ s t v last pt ms
  obtain ⟨hx,nx⟩ := tally_input w ((multiplicity_power w hp px p).1 am_refl)
  obtain ⟨c,f',prev,_,_,_⟩ := divisor_read_exists w hx nx
  have ye := am_one_right w (cd_axis w (count_read_counts w last.2).1)
  obtain ⟨r,pf,re⟩ := op_recurrence w hp (rpow_succ px ij py) free ye py unit prev last
  obtain ⟨l,mf,_⟩ := am_total w rm f'
  obtain ⟨d,pl,_⟩ := am_total w rp l
  have mr := az_exchange w pm (aq_comm w pm rm) mf pf pl
  have dm := ag_distrib w re mr (am_one_right w rm) ms
  have dp := ag_distrib w (ih c f' y l prev py mf) pl (am_one_right w rp) pt
  exact bezout_translate w pe dm dp

#print axioms op_geometric
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
