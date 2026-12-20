import BranchTraceDefinite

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

/-- Any one-cell reading that suffices to decide existence
    has one of the two signs. The sign follows from its value
    at the empty input alone. -/
theorem branch_trace_sign (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let flip := fun (A : X → X → Prop) i j => A j i
    let products := fun d R C W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ Z, takes d R C Z → P Z) →
        (∀ Z, P Z → P (fun F => flip (Z F))) →
        (∀ U V, P U → P V → P (fun F => ReadThrough Q (U F) (V F))) → P W
    let reportsAt := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (Z : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (Z F i j ↔ finds d R F)
    let signalsEmpty := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F, C F → (W F i j ↔ ¬ finds d R F)
    let readsExistence := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (Z : ((X → X → Prop) → Prop) → X → X → Prop) i j =>
      ∀ F G, C F → C G → (Z F i j ↔ Z G i j) → (finds d R F ↔ finds d R G)
    ∀ d R C, basic d R C → (∃ A, level d R A) →
      ∀ W, products d R C W → ∀ i j, readsExistence d R C W i j →
        reportsAt d R C W i j ∨ signalsEmpty d R C W i j := by
  intro equal move stage level finds blank named off point basic
  intro localCells takes flip products reportsAt signalsEmpty readsExistence
  intro d R C base parent W tree i j read
  obtain ⟨A,a⟩ := parent
  have one := base.2 A a
  have pos : finds d R (point A) := ⟨A,a,fun _ _ => Iff.rfl⟩
  have no : ¬ finds d R off := by
    rintro ⟨_,_,h⟩
    exact h ee
  have test (F : (X → X → Prop) → Prop) (f : C F) :=
    (branch_trace_definite w ee d R C W tree F f).2 i j
  rcases test off base.1 with on|gone
  · refine .inr ?_
    intro F f
    refine ⟨fun p x => no ((read _ F base.1 f ⟨fun _ => p,fun _ => on⟩).mpr x),?_⟩
    intro empty
    have dark : ¬ W (point A) i j :=
      fun p => no ((read _ _ base.1 one ⟨fun _ => p,fun _ => on⟩).mpr pos)
    exact (test F f).resolve_right (fun q => empty ((read _ F one f
      ⟨fun p => (dark p).elim,fun p => (q p).elim⟩).mp pos))
  refine .inl ?_
  intro F f
  have light := (test _ one).resolve_right (fun q => no ((read _ _ one base.1
    ⟨fun p => (q p).elim,fun p => (gone p).elim⟩).mp pos))
  refine ⟨fun p => (read _ _ one f ⟨fun _ => p,fun _ => light⟩).mp pos,?_⟩
  intro x
  exact (test F f).resolve_right (fun q => no ((read _ _ f base.1
    ⟨fun p => (q p).elim,fun p => (gone p).elim⟩).mp x))

#print axioms branch_trace_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
