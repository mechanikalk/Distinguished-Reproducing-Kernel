import BranchObstruction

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

/-- An observation with one accepted representative up to agreement
    distinguishes every pair under common returns. Translate the
    first candidate to a known hit and cancel the same translation. -/
theorem branch_single_context (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let same := fun d (F : (X → X → Prop) → Prop) U V =>
      ∀ A, level d Q A → (F (ReadThrough Q A U) ↔ F (ReadThrough Q A V))
    ∀ d R F, stable F → ∀ A, level d R A → F A →
      (∀ B, level d R B → F B → equal A B) →
      ∀ U V, level d R U → level d R V → (same d F U V ↔ equal U V) := by
  intro equal move stage level stable same d R F ok A a hit only U V u v
  refine ⟨?_,branch_equal_test Q e o d F ok U V⟩
  intro cmp
  obtain ⟨B,b,edge,_⟩ := branch_transitive w ee d R U A u a
  have h := branch_last Q e o d R U u
  have g := branch_last Q e o d R V v
  have bu : equal (ReadThrough Q B U) A :=
    fun i j => (branch_commute w ee edge.1 h i j).trans (edge.2 i j)
  have bv := (branch_terminal_product w ee d Q R B V b v R).mpr
    (fun _ _ => views_through v.1 (fun _ => Iff.rfl))
  have ab := only _ bv ((cmp B b).mp ((ok _ _ bu).mpr hit))
  exact branch_cancel_table w ee edge.1 h g (fun i j => (bu i j).trans (ab i j))

/-- The entry test of the literal return is binary at the terminal.
    It uses a composed table with the very same views. -/
theorem branch_return_entry (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let ask := fun S j U => ReadThrough Q U (ReadThrough Q S U) e j
    ∀ d R S, SameViews Q S → ∀ j, binary d R (ask S j) := by
  intro equal move stage level stable binary ask d R S s j
  constructor
  · intro U V eq
    have inside := branch_product_congr (Q:=Q) (show equal S S from fun _ _ => Iff.rfl) eq
    exact branch_product_congr (Q:=Q) eq inside e j
  intro U u
  have h := branch_last Q e o d R U u
  have z := views_product w.1 h (views_product w.1 s h)
  let A := ReadThrough Q U (ReadThrough Q S U)
  exact (branch_binary_entry w ee e A e j).2 A
    (((branch_leaf w ee).1 A z A).mpr (fun _ _ => Iff.rfl))

#print axioms branch_single_context
#print axioms branch_return_entry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
