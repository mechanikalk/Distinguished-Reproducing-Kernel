import BranchRepeatRead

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

/-- A single positive entry identifies its entire preimage on
    named tables. The tables in it have the same complete output. -/
theorem branch_repeat_fiber (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let normalized := fun m K (J : (X → X → Prop) → X → X → Prop) =>
      SameViews Q K ∧ (∀ U, blank U → blank (J U)) ∧
      ∀ U, SameViews Q U → ∃ A, level m A U ∧ equal (J U) (ReadThrough Q K A)
    ∀ m K J, normalized m K J → ∀ W, named W → ∀ i j, J W i j →
      ∃ S, level m S W ∧ ∀ U, named U →
        (J U i j ↔ level m S U) ∧ (J U i j ↔ equal (J W) (J U)) := by
  intro equal move stage level blank named normalized
  intro m K J norm W input i j hit
  obtain ⟨_,positive,_,read⟩ := branch_repeat_read w ee m K J norm
  obtain ⟨wLive,out⟩ := positive W input i j hit
  obtain ⟨S,s,first⟩ := norm.2.2 W wLive
  refine ⟨S,s,?_⟩
  intro U u
  have whole : J U i j ↔ equal (J W) (J U) := by
    refine ⟨fun h => ?_,fun same => (same i j).mp hit⟩
    exact ((branch_identify w ee out).2 i j hit _ (positive U u i j h).2).mp h
  refine ⟨⟨?_,?_⟩,whole⟩
  · intro h
    obtain ⟨A,a,last⟩ := norm.2.2 U (positive U u i j h).1
    have eq := branch_cancel_table w ee norm.1 a.1 s.1 (fun x y =>
      (last x y).symm.trans (((whole.mp h) x y).symm.trans (first x y)))
    obtain ⟨_,x,ex,st⟩ := a
    exact ⟨s.1,x,fun y => (eq e y).symm.trans (ex y),st⟩
  intro a
  exact (read S U a i j).mpr ((first i j).mp hit)

#print axioms branch_repeat_fiber
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
