import BranchHeightZero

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

/-- A single first parent has to work for both answers.
    Each continuation is required only on its own side of the cut. -/
theorem branch_height_step (w : rw_marked Q e o f M D P) :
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
    let direct := fun d R k W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → P i Y → P i Z →
          (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
          P j V) → P k W
    let accepted := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (C : (((X → X → Prop) → Prop) → Prop)) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → C F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let canGive := fun d R m S V C k => ∃ W, direct d R k W ∧ accepted d R m S V C W
    let yesSide := fun (C : (((X → X → Prop) → Prop) → Prop)) (A : X → X → Prop)
        (F : (X → X → Prop) → Prop) => C F ∧ F A
    let noSide := fun (C : (((X → X → Prop) → Prop) → Prop)) (A : X → X → Prop)
        (F : (X → X → Prop) → Prop) => C F ∧ ¬ F A
    let splitsAt := fun d R m S V C i A =>
      canGive d R m S V (yesSide C A) i ∧ canGive d R m S V (noSide C A) i
    ∀ d R U, level d R U → ∀ m S V, legal d R m S V →
      ∀ C i j, rc_count Q e o i → IntrinsicSum Q i e j →
        (canGive d R m S V C j ↔ finds d R (splitsAt d R m S V C i)) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro direct accepted canGive yesSide noSide splitsAt
  intro d R U u m S V ok C i j hi step
  have transfer (F : (X → X → Prop) → Prop) (f : binary d R F)
      (A B : X → X → Prop) (eq : equal A B) (a : level m S A)
      (pass : finds m S (V F) → V F A) : level m S B ∧ (finds m S (V F) → V F B) :=
    ⟨branch_change Q e o m S A B a eq,fun hit => ((ok.1 F f).1 A B a eq).mp (pass hit)⟩
  constructor
  · rintro ⟨W,path,out⟩
    obtain ⟨A,Y,Z,a,left,right,agree⟩ := (branch_height_top w d R U u j W path).2 i hi step
    refine ⟨A,a,⟨Y,left,?_⟩,Z,right,?_⟩
    · rintro F f ⟨c,yes⟩
      exact transfer F f _ _ ((agree F f).1 yes) (out F f c).1 (out F f c).2
    rintro F f ⟨c,no⟩
    exact transfer F f _ _ ((agree F f).2 no) (out F f c).1 (out F f c).2
  rintro ⟨A,a,⟨Y,left,y⟩,Z,right,z⟩
  let W := fun (F : (X → X → Prop) → Prop) x b => (F A ∧ Y F x b) ∨ (¬ F A ∧ Z F x b)
  have law (F : (X → X → Prop) → Prop) :
      (F A → equal (W F) (Y F)) ∧ (¬ F A → equal (W F) (Z F)) :=
    ⟨fun yes _ _ => ⟨fun h => (h.resolve_right (fun q => q.1 yes)).2,fun h => .inl ⟨yes,h⟩⟩,
      fun no _ _ => ⟨fun h => (h.resolve_left (fun q => no q.1)).2,fun h => .inr ⟨no,h⟩⟩⟩
  refine ⟨W,fun P stop ask => ask i j A Y Z W hi step a (left P stop ask)
    (right P stop ask) (fun F _ => law F),?_⟩
  intro F f c
  rcases f.2 A a with yes|no
  · have good := y F f ⟨c,yes⟩
    exact transfer F f _ _ (fun x b => ((law F).1 yes x b).symm) good.1 good.2
  have good := z F f ⟨c,no⟩
  exact transfer F f _ _ (fun x b => ((law F).2 no x b).symm) good.1 good.2

#print axioms branch_height_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
