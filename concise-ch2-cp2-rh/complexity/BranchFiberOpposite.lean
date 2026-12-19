import BranchFiberCompare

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

/-- Test whether any successful input lies over the opposite by
    resolving this one predicate on the same input archive. -/
theorem branch_fiber_opposite (Q : X → X → Prop) (e o : X) {f : X} :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let resolves := fun d R => ∀ C, clear d R C →
      (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let oppositeTest := fun d R (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        equal (cross (Y F)) (Y G) ∨ ¬ equal (cross (Y F)) (Y G)
    ∀ d R, resolves d R → ∀ m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))),
      clear d R (fun F => finds m S (V F)) →
      ∀ Y, visible d R Y → oppositeTest d R Y →
      ∀ F, binary d R F →
        (∃ G, binary d R G ∧ equal (cross (Y F)) (Y G) ∧ finds m S (V G)) ∨
        ¬ (∃ G, binary d R G ∧ equal (cross (Y F)) (Y G) ∧ finds m S (V G)) := by
  intro equal move stage level stable binary sameOn visible finds clear resolves opposite cross
  intro oppositeTest
  intro d R resolve m S V hit Y seen test F f
  refine resolve (fun G => equal (cross (Y F)) (Y G) ∧ finds m S (V G)) ⟨?_,?_⟩
  · intro G g
    rcases test F G f g with same|diff
    · rcases hit.1 G g with yes|no
      · exact .inl ⟨same,yes⟩
      exact .inr (fun h => no h.2)
    exact .inr (fun h => diff h.1)
  intro G H g h same
  have eq := seen G H g h same
  have law := hit.2 G H g h same
  exact ⟨fun a => ⟨fun i j => (a.1 i j).trans (eq i j),law.mp a.2⟩,
    fun a => ⟨fun i j => (a.1 i j).trans (eq i j).symm,law.mpr a.2⟩⟩

#print axioms branch_fiber_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
