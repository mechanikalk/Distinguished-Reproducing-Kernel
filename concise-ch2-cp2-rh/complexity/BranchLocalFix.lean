import BranchLocalHistory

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

/-- Fixing a single answer preserves the dependence on one parent
    for all available tables. On matching inputs all readings agree
    with the originals. A reading controlled by that parent is fixed. -/
theorem branch_local_fix (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let localOn := fun d R (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (g : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → C (g F)) ∧
      ∀ M, S M → initial d R (fun F => M (g F))
    let fixAt := fun (A : X → X → Prop) (p : Prop) (F : ((X → X → Prop) → Prop)) U =>
      (equal A U ∧ p) ∨ (¬ equal A U ∧ F U)
    let restrictTo := fun (g : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A p F => g (fixAt A p F)
    let unchanged := fun d R (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (g : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) A p =>
      ∀ F, binary d R F → (F A ↔ p) →
        ∀ M, S M → equal (M (g F)) (M (restrictTo g A p F))
    ∀ d R C S g, localOn d R C S g → ∀ A, level d R A → ∀ p : Prop, p ∨ ¬ p →
      localOn d R C S (restrictTo g A p) ∧ unchanged d R S g A p ∧
        ∀ M : (((X → X → Prop) → Prop) → X → X → Prop), fixedAt d R (fun F => M (g F)) A →
          ∀ F G, binary d R F → binary d R G →
            equal (M (restrictTo g A p F)) (M (restrictTo g A p G)) := by
  intro equal move stage level stable binary fixedAt initial localOn fixAt restrictTo unchanged
  intro d R C S g active A a p bit
  obtain ⟨valid,atA,carry,same⟩ := branch_fix_parent w ee d R A a p bit
  refine ⟨⟨fun F f => active.1 _ (valid F f),?_⟩,?_,?_⟩
  · intro M m
    obtain ⟨U,u,only⟩ := active.2 M m
    exact ⟨U,u,fun F G f h eq => only _ _ (valid F f) (valid G h) (carry F G U eq)⟩
  · intro F f hit M m
    obtain ⟨U,u,only⟩ := active.2 M m
    exact only F _ f (valid F f) (same F f hit U u)
  intro M only F G f h
  exact only _ _ (valid F f) (valid G h) ((atA F).trans (atA G).symm)

#print axioms branch_local_fix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
