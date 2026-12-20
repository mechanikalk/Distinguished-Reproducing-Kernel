import OPReverse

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

/-- Removing the greatest power of p leaves a positive cofactor.
    A further p in that cofactor would make the next power divide n. -/
theorem op_strip (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) :
    ∃ k d m, CountMultiplicity Q e o p n k ∧ rpow_at Q e o p k d ∧
      rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ am_mul Q e o d m n ∧ ¬ CountDvd Q e o p m := by
  obtain ⟨k,tk⟩ := tally_exists w (hit_weight w p) hn nn
  obtain ⟨⟨d,pk,m,hm,dm⟩,top⟩ := multiplicity_greatest w hp tk
  refine ⟨k,d,m,tk,pk,hm,fun mo => nn ((am_zero w dm).mpr (.inr mo)),dm,?_⟩
  rintro ⟨u,hu,pu⟩
  obtain ⟨j,kj⟩ := (an_group w).reversible.toProbeSum.total k e
  obtain ⟨a,dp,_⟩ := am_total w (ad_axis w dm) p
  have pj := rpow_succ pk kj (aq_comm w dp (cd_axis w hp.1))
  exact read_no_back w ⟨e,count_one w,am_one_live w,kj⟩
    (top j a pj ⟨u,hu,am_compose w dp pu dm⟩)

#print axioms op_strip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
