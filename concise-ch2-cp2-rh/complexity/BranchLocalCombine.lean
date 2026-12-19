import BranchLocalFix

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

/-- Resolve the first input of a combination by fixing its parent.
    The whole combined table and each of its later readings can
    then depend only on the parent controlling the second input. -/
theorem branch_local_combine (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let enlarge := fun (C : (((X → X → Prop) → Prop) → Prop)) (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (V W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      S W ∨ ∀ F G, C F → C G → equal (V F) (V G) → equal (W F) (W G)
    let mix := fun (C : (((X → X → Prop) → Prop) → Prop)) (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, C F → C G → equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    ∀ d R C S g, localOn d R C S g → ∀ Y Z V, S Y → S Z → mix C Y Z V →
      ∃ A, level d R A ∧ ∀ p : Prop, p ∨ ¬ p →
        localOn d R C (enlarge C S V) (restrictTo g A p) ∧ unchanged d R S g A p := by
  intro equal move stage level stable binary fixedAt initial localOn fixAt restrictTo unchanged
  intro enlarge mix
  intro d R C S g active Y Z V y z law
  obtain ⟨A,a,first⟩ := active.2 Y y
  refine ⟨A,a,?_⟩
  intro p bit
  obtain ⟨rest,unchanged,same⟩ := branch_local_fix w ee d R C S g active A a p bit
  refine ⟨⟨rest.1,?_⟩,unchanged⟩
  rintro M (old|via)
  · exact rest.2 M old
  obtain ⟨U,u,second⟩ := rest.2 Z z
  refine ⟨U,u,?_⟩
  intro F G f h eq
  have x := rest.1 F f
  have b := rest.1 G h
  exact via _ _ x b (law _ _ x b (same Y first F G f h) (second F G f h eq))

#print axioms branch_local_combine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
