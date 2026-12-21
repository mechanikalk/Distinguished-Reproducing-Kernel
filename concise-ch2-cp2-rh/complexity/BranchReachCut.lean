import BranchReachDual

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

/-- The original input is always available. Every available stage
    determines a split with both widths recovered from the same unit. -/
theorem branch_reach_cut (w : rw_marked Q e o f M D P) :
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let allowedStage := fun t (C : X → X → Prop) d h =>
      (SameRow Q h o ∨ C d h) ∧ ∀ n, rpow_at Q e o t n d → within n h
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d → ∀ C,
      allowedStage t C d o ∧
      (∀ h, within n h → C d h → allowedStage t C d h) ∧
      ∀ h, allowedStage t C d h → ∃ j q b,
        rpow_at Q e o t j q ∧ rpow_at Q e o t h b ∧ IntrinsicSum Q j h n := by
  intro within allowedStage
  intro t n d two power C
  refine ⟨⟨.inl am_refl,fun _ size => (branch_bounds w _ (rpow_count size)).1⟩,?_,?_⟩
  · intro h cap ok
    refine ⟨.inr ok,?_⟩
    intro m size
    have upper : ¬ ro_less Q e o m n :=
      fun lt => ro_strict w ((branch_depth_order w t m d n d two size power).mp lt) am_refl
    exact branch_scale_widen w h n m cap (rpow_count power) upper
  intro h allowed
  have cap := allowed.2 n power
  obtain ⟨j,hj,sum⟩ := branch_reach_distance w n h (rpow_count power) cap
  have ht := an_sum_axis w am_unit am_unit two
  obtain ⟨q,_,jq,_⟩ := rpow_total w ht hj
  obtain ⟨b,_,hb,_⟩ := rpow_total w ht cap.1
  exact ⟨j,q,b,jq,hb,sum⟩

#print axioms branch_reach_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
