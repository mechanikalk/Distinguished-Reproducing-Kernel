import BranchTraceReverse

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

/-- Marking a parent leaves a common positive table in either
    order of the product with the transpose. An empty marking
    leaves the blank table. -/
theorem branch_trace_diagonal (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let diag := fun A => ReadThrough Q A (flip A)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ H, (∀ A, level d R A →
        equal (diag A) H ∧ equal (diag (flip A)) H) →
        ∀ F, oneSource d R F → ∀ i j,
          (diag (raw d R F) i j ↔ finds d R F ∧ H i j) ∧
          (diag (flip (raw d R F)) i j ↔ finds d R F ∧ H i j) := by
  intro equal move stage level stable binary finds blank named contact
  intro appears oneSource raw flip diag
  intro t n d two power R r H common F input i j
  have law := branch_sparse_native w ee back face sq miss turn t n d two power R r F input.1
  have one := law.1.mpr input.2
  have posAt (hit : finds d R F) :
      equal (diag (raw d R F)) H ∧ equal (diag (flip (raw d R F))) H := by
    obtain ⟨A,a,p⟩ := hit
    have eq := law.2.2.2 A a p one
    have rev : equal (flip (raw d R F)) (flip A) := fun x y => eq y x
    exact ⟨fun x y => (branch_product_congr (Q:=Q) eq rev x y).trans ((common A a).1 x y),
      fun x y => (branch_product_congr (Q:=Q) rev eq x y).trans ((common A a).2 x y)⟩
  constructor
  · refine ⟨?_,fun h => ((posAt h.1).1 i j).mpr h.2⟩
    intro hit
    have yes : finds d R F := by
      obtain ⟨_,_,A,a,p,_⟩ := hit
      exact ⟨A,a,p⟩
    exact ⟨yes,((posAt yes).1 i j).mp hit⟩
  refine ⟨?_,fun h => ((posAt h.1).2 i j).mpr h.2⟩
  intro hit
  have yes : finds d R F := by
    obtain ⟨_,_,A,a,p,_⟩ := hit
    exact ⟨A,a,p⟩
  exact ⟨yes,((posAt yes).2 i j).mp hit⟩

#print axioms branch_trace_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
