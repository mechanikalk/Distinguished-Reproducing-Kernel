import BranchReachHalf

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

/-- With every stage available, the last square leaves just one part.
    The unit allowance therefore covers the remaining count at every depth. -/
theorem branch_reach_full (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let oneBudget := fun (_ : X) k h => SameRow Q k e ∧ SameRow Q h e
    let combinedBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ IntrinsicSum Q i a k ∧ IntrinsicSum Q j b h
    let generated := fun (L : (X → X → X → Prop) → Prop) B =>
      ∀ P : (X → X → X → Prop) → Prop, P oneBudget → (∀ A, L A → P A) →
        (∀ A C, P A → P C → P (combinedBudget A C)) → P B
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let allowedStage := fun t (C : X → X → Prop) d h =>
      (SameRow Q h o ∨ C d h) ∧ ∀ n, rpow_at Q e o t n d → within n h
    let stageRoom := fun t C L =>
      ∃ B, generated L B ∧ ∀ n d, rpow_at Q e o t n d →
        ∃ k u j q h b, rc_count Q e o k ∧ rc_count Q e o u ∧ B n k u ∧
          allowedStage t C d h ∧ rpow_at Q e o t j q ∧ rpow_at Q e o t h b ∧
          IntrinsicSum Q j h n ∧ ¬ ro_less Q e o k q
    let everyStage := fun (_ _ : X) => Q e e
    ∀ t, IntrinsicSum Q e e t → ∀ L, stageRoom t everyStage L := by
  intro oneBudget combinedBudget generated within allowedStage stageRoom everyStage
  intro t two L
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  refine ⟨oneBudget,fun _ unit _ _ => unit,?_⟩
  intro n d power
  have allowed := (branch_reach_cut w t n d two power everyStage).2.1 n
    (branch_bounds w n (rpow_count power)).2.1 ee
  exact ⟨e,e,o,e,n,d,he,he,⟨am_refl,am_refl⟩,allowed,rpow_zero (an_sum_axis w am_unit am_unit two),
    power,((an_group w).reversible.toProbeSum.zero (ra_origin w) n).1,fun lt => ro_strict w lt am_refl⟩

#print axioms branch_reach_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
