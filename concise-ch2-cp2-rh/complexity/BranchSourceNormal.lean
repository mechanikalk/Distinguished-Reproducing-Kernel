import BranchSourceRead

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

/-- A single relation gives all predecessors of the
    original return chain. It preserves blank sources and has the
    unit as common factor at every recovered depth. -/
theorem branch_source_normal (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
    let cycles := fun h (J : (X → X → Prop) → X → X → Prop) =>
      ∀ P : X → ((X → X → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun U => U)) →
        (∀ i A S, SameViews Q S → P i A → P i (fun U => ReadThrough Q S (A U))) →
        (∀ i j A S, rc_count Q e o i → IntrinsicSum Q i e j → SameViews Q S →
          P i A → P j (fun U => tie S (A U))) → P h J
    let normalized := fun m K (J : (X → X → Prop) → X → X → Prop) =>
      SameViews Q K ∧ (∀ U, blank U → blank (J U)) ∧
      ∀ U, SameViews Q U → ∃ A, level m A U ∧ equal (J U) (ReadThrough Q K A)
    let atStage := fun t h U i j => ∃ b S, rpow_at Q e o t h b ∧ level b S U ∧ S i j
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      normalized d Q (atStage t n) ∧
      ∃ J, cycles n J ∧ ∀ U, named U → equal (J U) (atStage t n U) := by
  intro equal move stage level blank named tie cycles normalized atStage
  intro t n d two power
  obtain ⟨J,route,norm⟩ := branch_repeat_canonical w ee t n d two power
  have read := branch_source_read w ee t n d two power J norm
  refine ⟨⟨norm.1,?_,?_⟩,J,route,read⟩
  · exact fun U no i j hit => norm.2.1 U no i j ((read U (.inr no) i j).mpr hit)
  intro U u
  obtain ⟨S,s,eq⟩ := norm.2.2 U u
  exact ⟨S,s,fun i j => (read U (.inl u) i j).symm.trans (eq i j)⟩

#print axioms branch_source_normal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
