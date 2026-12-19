import BranchFreshStock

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

/-- Pull each new entry back along the same input map. The old
    reading consulted by that entry depends on one parent. The
    supplied table therefore has a common parent, which also suffices
    for every reading derived from it on the reached inputs. -/
theorem branch_fresh_pull (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let localOn := fun d R (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (g : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → C (g F)) ∧
      ∀ M, S M → initial d R (fun F => M (g F))
    let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
    let fresh := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      (∀ F, C F → named (W F)) ∧
      ∀ F, C F → ∀ i j, ∃ M, S M ∧
        ∀ G, C G → equal (M F) (M G) → (W F i j ↔ W G i j)
    ∀ d R C S g, localOn d R C S g → ∀ V, fresh C S V →
      localOn d R C (enlarge C S V) g := by
  intro equal move stage level stable binary fixedAt initial blank named localOn enlarge fresh
  intro d R C S g prior V add
  refine ⟨prior.1,?_⟩
  intro W read
  rcases read with old|via
  · exact prior.2 W old
  have single : initial d R (fun F => V (g F)) := by
    refine (branch_supplied_cells w ee d R (fun F => V (g F))
      (fun F f => add.1 (g F) (prior.1 F f))).mp ?_
    intro F f i j
    obtain ⟨M,m,cell⟩ := add.2 (g F) (prior.1 F f) i j
    obtain ⟨A,a,h⟩ := prior.2 M m
    exact ⟨A,a,fun G q same => cell (g G) (prior.1 G q) (h F G f q same)⟩
  obtain ⟨A,a,h⟩ := single
  exact ⟨A,a,fun F G f q same =>
    via (g F) (g G) (prior.1 F f) (prior.1 G q) (h F G f q same)⟩

#print axioms branch_fresh_pull
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
