import BranchHeightTest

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

/-- The zero test and simultaneous restrictions determine
    every threshold without mentioning a route. Existence is supplied
    by the original parent paths. No evaluation rule is assumed. -/
theorem branch_height_law (w : rw_marked Q e o f M D P) :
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
    let yesSide := fun (C : (((X → X → Prop) → Prop) → Prop)) (A : X → X → Prop)
        (F : (X → X → Prop) → Prop) => C F ∧ F A
    let noSide := fun (C : (((X → X → Prop) → Prop) → Prop)) (A : X → X → Prop)
        (F : (X → X → Prop) → Prop) => C F ∧ ¬ F A
    let branchLaw := fun d R m S V
        (J : ((((X → X → Prop) → Prop) → Prop) → X → Prop)) =>
      (∀ C, clear d R C → ∀ k, SameRow Q k o → (J C k ↔ unanimous d R m S V C)) ∧
      ∀ C, clear d R C → ∀ i j, rc_count Q e o i → IntrinsicSum Q i e j →
        (J C j ↔ ∃ A, level d R A ∧ J (yesSide C A) i ∧ J (noSide C A) i)
    ∀ d R A, level d R A → resolves d R → ∀ m S, (∃ U, level m S U) → ∀ V, legal d R m S V →
      branchLaw d R m S V (canGive d R m S V) ∧
      ∀ J, branchLaw d R m S V J → ∀ C, clear d R C → ∀ k, rc_count Q e o k →
        (J C k ↔ canGive d R m S V C k) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro clear resolves direct unanimous accepted canGive yesSide noSide branchLaw
  intro d R A a resolve m S live V ok
  have real : branchLaw d R m S V (canGive d R m S V) :=
    ⟨branch_height_zero w d R A a resolve m S live V ok,
      fun C _ => branch_height_step w d R A a m S V ok C⟩
  refine ⟨real,?_⟩
  intro J laws C test k hk
  refine rc_induct hk (fun i => ∀ D, clear d R D →
    (J D i ↔ canGive d R m S V D i)) ?_ ?_ C test
  · intro i io D check
    exact (laws.1 D check i io).trans (real.1 D check i io).symm
  intro i j hi ih step D check
  have sides := (branch_height_sides Q e o d R D check).1
  refine (laws.2 D check i j hi step).trans (Iff.trans ?_ (real.2 D check i j hi step).symm)
  constructor
  · rintro ⟨U,u,left,right⟩
    exact ⟨U,u,(ih _ (sides U u).1).mp left,(ih _ (sides U u).2).mp right⟩
  rintro ⟨U,u,left,right⟩
  exact ⟨U,u,(ih _ (sides U u).1).mpr left,(ih _ (sides U u).2).mpr right⟩

#print axioms branch_height_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
