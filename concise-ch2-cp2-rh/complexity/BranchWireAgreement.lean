import BranchWireStable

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

/-- The record of a fixed sequence of answers is unchanged on
    replacing an input by any input giving those answers. -/
theorem branch_wire_agreement (Q : X → X → Prop) (e o : X) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let reads := fun d R (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, binary d R F → B F ∨ ¬ B F) ∧
      ∀ F G, binary d R F → binary d R G → equal (M F) (M G) → (B F ↔ B G)
    let readings := fun d R M h D =>
      ∀ P : X → (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun _ _ => Q e e)) →
        (∀ i j C B, rc_count Q e o i → IntrinsicSum Q i e j → reads d R M B →
          P i C → P j (fun F G => C F G ∧ (B F ↔ B G))) → P h D
    let congruent := fun d R (D : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → D F F) ∧
      ∀ F G, binary d R F → binary d R G → D F G →
        ∀ H, binary d R H → (D F H ↔ D G H)
    ∀ d R M h D, readings d R M h D → congruent d R D := by
  intro equal move stage level stable binary reads readings congruent
  intro d R M h D tests
  refine tests (fun _ E => congruent d R E) ?_ ?_
  · exact fun _ _ => ⟨fun _ _ => ee,fun _ _ _ _ _ _ _ => Iff.rfl⟩
  intro i j E B hi step bit prior
  refine ⟨fun F f => ⟨prior.1 F f,Iff.rfl⟩,?_⟩
  intro F G f g both H u
  have same := prior.2 F G f g both.1 H u
  exact ⟨fun v => ⟨same.mp v.1,both.2.symm.trans v.2⟩,
    fun v => ⟨same.mpr v.1,both.2.trans v.2⟩⟩

#print axioms branch_wire_agreement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
