import BranchPoolIterate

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

/-- Every repeated member operation takes live
    inputs to their ancestors at the corresponding level. The
    input need not use a preferred name for that row. -/
theorem branch_pool_follow (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let square := fun A => ReadThrough Q A A
    let mergedTables := fun (F : (X → X → Prop) → Prop) i j => ∃ U, F U ∧ U i j
    let respectsPools := fun H : (X → X → Prop) → X → X → Prop =>
      (∀ U, SameViews Q U → equal (H U) (square U)) ∧
      ∀ F, (∀ U, F U → SameViews Q U) → ∀ T, equal T (mergedTables F) →
        ∀ i j, H T i j ↔ ∃ U, F U ∧ H U i j
    let memberSteps := fun (H : (X → X → Prop) → X → X → Prop) n J =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun T => T)) →
        (∀ i j K, rc_count Q e o i → IntrinsicSum Q i e j → P i K → P j (fun T => K (H T))) →
        P n J
    ∀ t, IntrinsicSum Q e e t → ∀ H, respectsPools H → ∀ h J, memberSteps H h J →
      ∃ b, rpow_at Q e o t h b ∧ ∀ U, SameViews Q U → level b (J U) U := by
  intro equal move stage level square mergedTables respectsPools memberSteps
  intro t two H rule h J path
  have ht := an_sum_axis w am_unit am_unit two
  refine path (fun i V => ∃ b, rpow_at Q e o t i b ∧
    ∀ U, SameViews Q U → level b (V U) U) ?_ ?_
  · intro i zero
    exact ⟨e,rpow_move w (rpow_zero ht) am_refl (am_rev zero) am_refl,
      fun U u => ((branch_leaf w ee).1 U u U).mpr (fun _ _ => Iff.rfl)⟩
  rintro i j K _ step ⟨b,size,law⟩
  obtain ⟨c,prod,_⟩ := am_total w ht b
  have twice := ad_right w (an_group w) two am_one_left am_one_left prod
  refine ⟨c,rpow_succ size step prod,?_⟩
  intro U u
  have live := views_congr (views_product w.1 u u) (fun x y => (rule.1 U u x y).symm)
  exact (branch_project w b c (branch_power_cancel w two size).1 twice _ _).mpr
    ⟨u,branch_change Q e o b _ _ _ (law _ live) (rule.1 U u)⟩

#print axioms branch_pool_follow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
