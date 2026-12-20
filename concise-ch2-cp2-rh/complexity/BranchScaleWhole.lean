import BranchScaleSeparate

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

/-- Measuring the varying input itself supplies a single
    schedule with room at every level. The base measurement suffices. -/
theorem branch_scale_whole (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let reflects := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F G, binary d R F → binary d R G → (equal (W F) (W G) ↔ sameOn d R F G)
    let room := fun (B : X → X → Prop) i j =>
      ∃ k h, rc_count Q e o k ∧ rc_count Q e o h ∧ B k h ∧
        ¬ ro_less Q e o k i ∧ ¬ ro_less Q e o h j
    let oneBudget := fun (_ : X) k h => SameRow Q k e ∧ SameRow Q h e
    let enough := fun t (B : X → X → X → Prop) =>
      ∀ n d, rpow_at Q e o t n d → room (B n) d d
    let combinedBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ IntrinsicSum Q i a k ∧ IntrinsicSum Q j b h
    let generated := fun (L : (X → X → X → Prop) → Prop) B =>
      ∀ P : (X → X → X → Prop) → Prop, P oneBudget → (∀ A, L A → P A) →
        (∀ A C, P A → P C → P (combinedBudget A C)) → P B
    let completeScale := fun t L => ∃ B, generated L B ∧ enough t B
    let lossless := fun d R b => ∃ Y, fits d R b Y ∧ reflects d R Y
    let width := fun t (test : X → Prop) r => rc_count Q e o r ∧
      ∀ h b, rpow_at Q e o t h b → (test b ↔ ¬ ro_less Q e o h r)
    let inputSize := fun t R n r =>
      ∃ d, rpow_at Q e o t n d ∧ width t (lossless d R) r
    let baseBudget := fun (size : X → X → Prop) n k h => size n k ∧ SameRow Q k h
    let productBudget := fun (B C : X → X → X → Prop) (n k h : X) =>
      ∃ i j a b, rc_count Q e o i ∧ rc_count Q e o j ∧ rc_count Q e o a ∧ rc_count Q e o b ∧
        B n i j ∧ C n a b ∧ am_mul Q e o i a k ∧ am_mul Q e o j b h
    let underBudget := fun (A C : X → X → X → Prop) =>
      ∀ n k h, rc_count Q e o n → rc_count Q e o k → rc_count Q e o h → C n k h → room (A n) k h
    let computed := fun size B => ∀ P : (X → X → X → Prop) → Prop,
      P oneBudget → P (baseBudget size) →
      (∀ A C, P A → P C → P (combinedBudget A C)) →
      (∀ A C, P A → P C → P (productBudget A C)) →
      (∀ A C, P A → underBudget A C → P C) → P B
    ∀ t, IntrinsicSum Q e e t → ∀ R, SameViews Q R →
      completeScale t (computed (inputSize t R)) := by
  intro equal move stage level stable binary sameOn fits reflects room
  intro oneBudget enough combinedBudget generated completeScale lossless width inputSize baseBudget productBudget
  intro underBudget computed
  intro t two R r
  refine ⟨baseBudget (inputSize t R),fun _ _ use _ => use _ (fun _ _ base _ _ _ => base),?_⟩
  intro n d power
  have hd := (branch_power_cancel w two power).1
  have le : ¬ ro_less Q e o d d := fun lt => ro_strict w lt am_refl
  exact ⟨d,d,hd,hd,⟨(branch_scale_measure w ee t n d two power R r d).2.mpr am_refl,
    am_refl⟩,le,le⟩

#print axioms branch_scale_whole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
