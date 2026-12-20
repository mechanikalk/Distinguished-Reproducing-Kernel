import BranchHeightSides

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

/-- Whether a given height suffices is definite for every
    task and every definite context. The selector is used on a test
    of both continuations on the same parent. -/
theorem branch_height_test (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ R F, SameViews Q R → binary d R F →
        level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
        ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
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
    ∀ d R, SameViews Q R → resolves d R → ∀ take, rule d take →
      ∀ m S, SameViews Q S → ∀ pick, rule m pick → ∀ V, legal d R m S V →
      ∀ k, rc_count Q e o k → ∀ C, clear d R C →
        canGive d R m S V C k ∨ ¬ canGive d R m S V C k := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro clear resolves rule direct accepted canGive
  intro d R r resolve take input m S s pick select V ok k hk
  have unit (b : X) (T : X → X → Prop) : binary b T (fun _ => Q e e) :=
    ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inl ee⟩
  have a := (input R _ r (unit d R)).1
  have live := (select S _ s (unit m S)).1
  refine rc_induct hk (fun i => ∀ C, clear d R C →
    canGive d R m S V C i ∨ ¬ canGive d R m S V C i) ?_ ?_
  · intro i io C test
    have base := branch_height_zero w d R _ a resolve m S ⟨_,live⟩ V ok C test i io
    rcases branch_height_common Q e o ee d R resolve m S s pick select V ok C test with yes|no
    · exact .inl (base.mpr yes)
    exact .inr (fun path => no (base.mp path))
  intro i j hi ih step C test
  have sides := branch_height_sides Q e o d R C test
  have both : binary d R (fun A => canGive d R m S V (fun F => C F ∧ F A) i ∧
      canGive d R m S V (fun F => C F ∧ ¬ F A) i) := by
    refine ⟨sides.2 m S V i,?_⟩
    intro U u
    rcases ih _ (sides.1 U u).1 with left|no
    · rcases ih _ (sides.1 U u).2 with right|no
      · exact .inl ⟨left,right⟩
      exact .inr (fun z => no z.2)
    exact .inr (fun z => no z.1)
  have cmp := branch_height_step w d R _ a m S V ok C i j hi step
  obtain ⟨u,pass,_⟩ := input R _ r both
  rcases both.2 _ u with yes|no
  · exact .inl (cmp.mpr (pass.mp yes))
  exact .inr (fun run => no (pass.mpr (cmp.mp run)))

#print axioms branch_height_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
