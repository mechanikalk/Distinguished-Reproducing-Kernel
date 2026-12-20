import BranchSparsePin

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

/-- Every original probe supplies a definite marking directly.
    Its parent can be expressed before obtaining a witness, including
    when the required table is ineligible. -/
theorem branch_sparse_input (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let target := fun S i j u v =>
      ∃ x p, move S i x ∧ ap_value Q e o x j p ∧ ap_value Q e o u v p
    let point := fun A => fun V => equal A V
    let square := fun U => ReadThrough Q U U
    let literalAt := fun m R (F : (X → X → Prop) → Prop) S i j =>
      ∀ U, level m R U → (F (square U) ↔ query S i j U)
    ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R, SameViews Q R → ∀ S, SameViews Q S → ∀ i j,
        binary d R (point (target S i j)) ∧ literalAt m R (point (target S i j)) S i j := by
  intro equal move stage level stable binary query target point square
  intro literalAt
  intro d m hd dd R r S s i j
  have read := branch_query w ee back face sq miss S s i j
  constructor
  · rcases (branch_query_test w ee back face sq miss d hd R S r s i j).1 with a|no
    · exact branch_table_test w ee d R _ a
    constructor
    · intro U V eq
      exact ⟨fun p x y => (p x y).trans (eq x y),fun p x y => (p x y).trans (eq x y).symm⟩
    intro A a
    exact .inr (fun eq => no (branch_change Q e o d R A _ a (fun x y => (eq x y).symm)))
  intro U u
  exact (read.2.2 U ((branch_project w d m hd dd R U).mp u).1).symm

#print axioms branch_sparse_input
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
