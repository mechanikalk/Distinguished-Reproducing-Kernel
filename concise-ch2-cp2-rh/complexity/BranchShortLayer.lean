import BranchCoverLower

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- A shorter doubling depth can still reach the predecessor
    count only when that count is the unit and the shorter depth
    is zero. -/
theorem branch_short_layer (w : rw_marked Q e o f M D P) :
    ∀ t n d p h b, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      rc_count Q e o p → IntrinsicSum Q p e d → rpow_at Q e o t h b →
      ¬ ro_less Q e o b p → ro_less Q e o h n → SameRow Q p e ∧ SameRow Q h o := by
  intro t n d p h b two nd hp step power limit short
  have ht := an_sum_axis w am_unit am_unit two
  have unit : rpow_at Q e o t o e := rpow_zero ht
  have he := (branch_power_cancel w two unit).1
  have hb := (branch_power_cancel w two power).1
  have bd := (branch_depth_order w t h b n d two power nd).mp short
  have bp := (branch_cut_successor w hp step hb bd).resolve_left limit
  have next : IntrinsicSum Q b e d := (ag_rows w bp am_refl am_refl).mpr step
  have be : SameRow Q b e := by
    rcases ro_total w (rc_self w hb) (rc_self w he) with same|lt|gt
    · exact same
    · have live := (branch_positive_power w (ro_rise w (ro_unit w).1 (ro_unit w) two) power).2
      exact (live (branch_first w hb lt)).elim
    obtain ⟨j,hj⟩ := (an_group w).reversible.toProbeSum.total h e
    obtain ⟨m,prod,_⟩ := am_total w ht b
    have twice := ad_right w (an_group w) two am_one_left am_one_left prod
    have dm := (branch_shift w hb twice he next).mp gt
    have nj := (branch_depth_order w t n d j m two nd (rpow_succ power hj prod)).mpr dm
    rcases branch_cut_successor w (rpow_count power) hj (rpow_count nd) nj with low|eq
    · exact (ro_reverse w short low).elim
    exact (ro_strict w short (am_rev eq)).elim
  exact ⟨am_trans (am_rev bp) be,(rpow_faithful w two power unit).mp be⟩

#print axioms branch_short_layer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
