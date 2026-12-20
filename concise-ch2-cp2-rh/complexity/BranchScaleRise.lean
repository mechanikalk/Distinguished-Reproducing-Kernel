import BranchScaleRecord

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

/-- The number of alternatives exceeds the depth at every split.
    The next depth reaches at most the preceding number of alternatives,
    and doubling that positive count strictly increases it. -/
theorem branch_scale_rise (w : rw_marked Q e o f M D P) :
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ro_less Q e o n d := by
  intro t n d two power
  refine rpow_induct power (fun i x => ro_less Q e o i x) ?_ ?_
  · intro _ _ io xe
    exact ro_lt_rows w ((ro_pos_iff w).mp (ro_unit w)) (am_rev io) (am_rev xe)
  intro _ _ x _ prior ih step prod
  have xx := ad_right w (an_group w) two am_one_left am_one_left prod
  have hx := (branch_power_cancel w two prior).1
  have live := (branch_positive_power w (ro_rise w (ro_unit w).1 (ro_unit w) two) prior).2
  have larger := (roc_gap w hx (branch_add w hx hx xx)).mpr ⟨x,hx,live,xx⟩
  have next := rc_succ (rpow_count prior) step
  rcases ro_total w (rc_self w next) (rc_self w hx) with same|lt|gt
  · exact ro_lt_rows w larger (am_rev same) am_refl
  · exact ro_trans w lt larger
  rcases branch_cut_successor w (rpow_count prior) step hx gt with low|eq
  · exact (ro_reverse w ih low).elim
  exact (ro_strict w ih (am_rev eq)).elim

#print axioms branch_scale_rise
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
