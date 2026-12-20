import BranchSparseDecision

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

/-- Silencing one parent respects agreement and definiteness.
    It neither changes the parent needed for any given cell nor
    requires a test of the other marks. -/
theorem branch_sparse_skip (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let cells := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, binary d R G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let skip := fun A (F : (X → X → Prop) → Prop) U => F U ∧ ¬ equal A U
    ∀ d R A, level d R A →
      (∀ F, binary d R F → binary d R (skip A F)) ∧
      ∀ W, cells d R W → cells d R (fun F => W (skip A F)) := by
  intro equal move stage level stable binary cells skip
  intro d R A a
  have valid (F : (X → X → Prop) → Prop) (f : binary d R F) : binary d R (skip A F) := by
    have test := branch_table_test w ee d R A a
    constructor
    · intro U V eq
      have x := test.1 U V eq
      have y := f.1 U V eq
      exact ⟨fun h => ⟨y.mp h.1,fun p => h.2 (x.mpr p)⟩,
        fun h => ⟨y.mpr h.1,fun p => h.2 (x.mp p)⟩⟩
    intro U u
    rcases f.2 U u with z|no
    · rcases test.2 U u with same|apart
      · exact .inr (fun h => h.2 same)
      exact .inl ⟨z,apart⟩
    exact .inr (fun h => no h.1)
  refine ⟨valid,?_⟩
  intro W each F f i j
  obtain ⟨B,b,read⟩ := each _ (valid F f) i j
  refine ⟨B,b,?_⟩
  intro G g eq
  exact read _ (valid G g) ⟨fun h => ⟨eq.mp h.1,h.2⟩,fun h => ⟨eq.mpr h.1,h.2⟩⟩

#print axioms branch_sparse_skip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
