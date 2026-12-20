import BranchRepeatPoints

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

/-- Distinguishing all singleton inputs requires an output level
    at least as deep as the parent level, even over another reference. -/
theorem branch_repeat_bound (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let point := fun A => fun V => equal A V
    let separatesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ A B, level d R A → level d R B → equal (W (point A)) (W (point B)) → equal A B
    ∀ t n d h m, IntrinsicSum Q e e t → rpow_at Q e o t n d → rpow_at Q e o t h m →
      ∀ R, SameViews Q R → ∀ W, separatesPoints d R W → ∀ S, SameViews Q S →
        (∀ A, level d R A → level m S (W (point A))) → ¬ ro_less Q e o h n := by
  intro equal move stage level point separatesPoints t n d h m two power size R r W sep S s fit lt
  have hd := (branch_power_cancel w two power).1
  have hm := (branch_power_cancel w two size).1
  have source := branch_index_level w ee t n d two power R r
  have room := branch_index_level w ee t h m two size S s
  obtain ⟨H,count,used⟩ :=
    branch_distinct_images w d hd (level d R) source (fun A => W (point A)) sep
  have short := (branch_depth_order w t h m n d two size power).mp lt
  refine branch_size_mono w d m hd hm H (level m S) count room ?_ short
  intro U u
  obtain ⟨A,a,eq⟩ := used U u
  exact branch_change Q e o m S _ U (fit A a) eq

#print axioms branch_repeat_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
