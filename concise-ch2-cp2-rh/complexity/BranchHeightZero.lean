import BranchHeightTags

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

/-- With no split every returned value agrees with one table.
    When the context is empty any eligible table suffices. -/
theorem branch_height_zero (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
      (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
      ∀ A, level m S A → H A ∨ ¬ H A
    let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    let resolves := fun d R => ∀ C, clear d R C →
      (∃ F, binary d R F ∧ C F) ∨ ¬ (∃ F, binary d R F ∧ C F)
    let direct := fun d R k W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → P i Y → P i Z →
          (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
          P j V) → P k W
    let unanimous := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (C : (((X → X → Prop) → Prop) → Prop)) =>
      ∃ A, level m S A ∧ ∀ F, binary d R F → C F → finds m S (V F) → V F A
    let accepted := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (C : (((X → X → Prop) → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → C F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let canGive := fun d R m S V C k => ∃ W, direct d R k W ∧ accepted d R m S V C W
    ∀ d R A, level d R A → resolves d R → ∀ m S, (∃ U, level m S U) →
      ∀ V, legal d R m S V → ∀ C, clear d R C → ∀ k, SameRow Q k o →
        (canGive d R m S V C k ↔ unanimous d R m S V C) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro clear resolves direct unanimous accepted canGive
  intro d R A a resolve m S live V ok C test k zero
  constructor
  · rintro ⟨W,run,out⟩
    obtain ⟨T,fixed⟩ := (branch_height_top w d R A a k W run).1 zero
    rcases resolve C test with ⟨F,f,c⟩|none
    · refine ⟨T,branch_change Q e o m S _ T (out F f c).1 (fixed F f),?_⟩
      intro G g u hit
      exact ((ok.1 G g).1 _ T (out G g u).1 (fixed G g)).mp ((out G g u).2 hit)
    obtain ⟨U,v⟩ := live
    exact ⟨U,v,fun F f c _ => (none ⟨F,f,c⟩).elim⟩
  rintro ⟨U,u,good⟩
  exact ⟨fun _ => U,fun _ leaf _ => leaf k U (rc_null zero),
    fun F f c => ⟨u,good F f c⟩⟩

#print axioms branch_height_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
