import BranchScaleWiden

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

/-- Both joining two counts and taking one copy for each
    member of a second count fit one step higher on these levels. -/
theorem branch_scale_pair (w : rw_marked Q e o f M D P) :
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let tower := fun t i n => ∃ x, rpow_at Q e o t i x ∧ rpow_at Q e o t x n
    ∀ t i x j y, IntrinsicSum Q e e t → tower t i x → tower t j y → IntrinsicSum Q i e j →
      ∀ a b k, within x a → within x b → rc_count Q e o k →
        (IntrinsicSum Q a b k → within y k) ∧ (am_mul Q e o a b k → within y k) := by
  intro within tower
  intro t i x j y two first second step a b k ha hb hk
  obtain ⟨square,u,xx,le⟩ := branch_scale_square w t i x j y two first second step
  obtain ⟨_,_,power⟩ := first
  have hx := (branch_power_cancel w two power).1
  have live := (branch_positive_power w (ro_rise w (ro_unit w).1 (ro_unit w) two) power).2
  exact ⟨fun sum => branch_scale_widen w k u y (branch_bound_add w x u a b k hx xx ha hb sum)
      (branch_add w hx hx xx) le,
    fun prod => ⟨hk,branch_scale_product w x y a b k hx live square ha hb prod hk⟩⟩

#print axioms branch_scale_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
