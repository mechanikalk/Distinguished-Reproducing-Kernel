import BranchHeightCut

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

/-- Every first parent leaves a side needing at least
    the predecessor height. Some first parent has both sides within
    that height, with equality on at least one side. -/
theorem branch_height_balance (w : rw_marked Q e o f M D P) :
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
    let height := fun d R m S V C j => rc_count Q e o j ∧
      ∀ k, rc_count Q e o k → (canGive d R m S V C k ↔ ¬ ro_less Q e o k j)
    ∀ d R U, level d R U → ∀ m S V, legal d R m S V → ∀ C i j, rc_count Q e o i →
      IntrinsicSum Q i e j → height d R m S V C j →
      (∀ A, level d R A → ∀ a b, height d R m S V (yesSide C A) a →
        height d R m S V (noSide C A) b → ¬ ro_less Q e o a i ∨ ¬ ro_less Q e o b i) ∧
      ∃ A, level d R A ∧ ∀ a b, height d R m S V (yesSide C A) a →
        height d R m S V (noSide C A) b →
          ¬ ro_less Q e o i a ∧ ¬ ro_less Q e o i b ∧ (SameRow Q a i ∨ SameRow Q b i) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro direct accepted canGive yesSide noSide height
  intro d R U u m S V ok C i j hi ij price
  have cut := branch_height_cut w d R U u m S V ok C i j hi ij price
  have need : ∀ A, level d R A → ∀ a b, height d R m S V (yesSide C A) a →
      height d R m S V (noSide C A) b → ¬ ro_less Q e o a i ∨ ¬ ro_less Q e o b i := by
    intro A valid a b left right
    have ra := (branch_bounds w a left.1).2.1.2
    have rb := (branch_bounds w b right.1).2.1.2
    rcases ro_total w (rc_self w left.1) (rc_self w right.1) with eq|lt|gt
    · exact .inl ((cut a left.1).mp ⟨A,valid,(left.2 a left.1).mpr ra,
        (right.2 a left.1).mpr (fun x => ro_strict w x eq)⟩)
    · exact .inr ((cut b right.1).mp ⟨A,valid,(left.2 b right.1).mpr
        (fun x => ro_reverse w lt x),(right.2 b right.1).mpr rb⟩)
    exact .inl ((cut a left.1).mp ⟨A,valid,(left.2 a left.1).mpr ra,
      (right.2 a left.1).mpr (fun x => ro_reverse w gt x)⟩)
  obtain ⟨A,valid,y,z⟩ := (cut i hi).mpr (branch_bounds w i hi).2.1.2
  refine ⟨need,A,valid,?_⟩
  intro a b left right
  have ia := (left.2 i hi).mp y
  have ib := (right.2 i hi).mp z
  have pin (q : X) (hq : rc_count Q e o q) (iq : ¬ ro_less Q e o i q)
      (qi : ¬ ro_less Q e o q i) : SameRow Q q i := by
    rcases ro_total w (rc_self w hq) (rc_self w hi) with eq|lt|gt
    · exact eq
    · exact (qi lt).elim
    exact (iq gt).elim
  refine ⟨ia,ib,?_⟩
  rcases need A valid a b left right with x|x
  · exact .inl (pin a left.1 ia x)
  exact .inr (pin b right.1 ib x)

#print axioms branch_height_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
