import BranchLocalCombine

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

/-- After fixing the controlling answer, all inputs enter the same
    continuation. Determine it on one actual input in the restricted
    family. No decision about an unreachable input is used. -/
theorem branch_local_question (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let probe := fun (C : (((X → X → Prop) → Prop) → Prop)) (M : (((X → X → Prop) → Prop) → X → X → Prop)) (B : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, C F → B F ∨ ¬ B F) ∧
      ∀ F G, C F → C G → equal (M F) (M G) → (B F ↔ B G)
    ∀ d R C S g, localOn d R C S g → ∀ M B, S M → probe C M B →
      ∃ A, level d R A ∧ ∀ p : Prop, p ∨ ¬ p →
        unchanged d R S g A p ∧
          (localOn d R (fun F => C F ∧ B F) S (restrictTo g A p) ∨
           localOn d R (fun F => C F ∧ ¬ B F) S (restrictTo g A p)) := by
  intro equal move stage level stable binary fixedAt initial localOn fixAt restrictTo unchanged
  intro probe
  let off := fun _ : X → X → Prop => ¬ Q e e
  intro d R C S g active M B m test
  obtain ⟨A,a,only⟩ := active.2 M m
  refine ⟨A,a,?_⟩
  intro p bit
  obtain ⟨rest,kept,same⟩ := branch_local_fix w ee d R C S g active A a p bit
  have empty : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun x => x ee)⟩
  have compare (F : (X → X → Prop) → Prop) (f : binary d R F) :=
    test.2 _ _ (rest.1 off empty) (rest.1 F f) (same M only off F empty f)
  refine ⟨kept,?_⟩
  rcases test.1 _ (rest.1 off empty) with hit|miss
  · exact .inl ⟨fun F f => ⟨rest.1 F f,(compare F f).mp hit⟩,rest.2⟩
  exact .inr ⟨fun F f => ⟨rest.1 F f,fun yes => miss ((compare F f).mpr yes)⟩,rest.2⟩

#print axioms branch_local_question
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
