import BranchRunBound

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

/-- Assemble two continuations by asking exactly the answer at the
    specified parent. Only correctness on their respective sides
    is required. -/
theorem branch_direct_step (Q : X → X → Prop) (e o : X) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let direct := fun d R k W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → P i Y → P i Z →
          (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
          P j V) → P k W
    ∀ d R i j, rc_count Q e o i → IntrinsicSum Q i e j →
      ∀ A, level d R A → ∀ W : (((X → X → Prop) → Prop) → X → X → Prop),
        (∀ p : Prop, p ∨ ¬ p → ∃ V, direct d R i V ∧
          ∀ F, binary d R F → (F A ↔ p) → equal (W F) (V F)) →
        direct d R j W := by
  intro equal move stage level stable binary direct
  intro d R i j hi step A a W parts
  obtain ⟨Y,sy,y⟩ := parts (Q e e) (.inl ee)
  obtain ⟨Z,sz,z⟩ := parts (¬ Q e e) (.inr (fun h => h ee))
  intro P leaf test
  refine test i j A Y Z W hi step a (sy P leaf test) (sz P leaf test) ?_
  intro F f
  exact ⟨fun hit => y F f ⟨fun _ => ee,fun _ => hit⟩,
    fun miss => z F f ⟨fun t => (miss t).elim,fun t => (t ee).elim⟩⟩

#print axioms branch_direct_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
