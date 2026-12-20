import BranchHeightUnique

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

/-- If the least height is a successor, the least common
    allowance for both sides after one first split is exactly the
    predecessor. The parent is chosen before either answer is known. -/
theorem branch_height_cut (w : rw_marked Q e o f M D P) :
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
    let height := fun d R m S V C j => rc_count Q e o j ∧
      ∀ k, rc_count Q e o k → (canGive d R m S V C k ↔ ¬ ro_less Q e o k j)
    ∀ d R U, level d R U → ∀ m S V, legal d R m S V → ∀ C i j, rc_count Q e o i →
      IntrinsicSum Q i e j → height d R m S V C j →
      ∀ k, rc_count Q e o k → (finds d R (splitsAt d R m S V C k) ↔ ¬ ro_less Q e o k i) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro direct accepted canGive yesSide noSide splitsAt height
  intro d R U u m S V ok C i j hi ij price k hk
  obtain ⟨l,kl⟩ := (an_group w).reversible.toProbeSum.total k e
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  have moveLt := branch_prefix_order w e i k j l he hi hk (an_swap w ij) (an_swap w kl)
  exact (branch_height_step w d R U u m S V ok C k l hk kl).symm.trans
    ((price.2 l (rc_succ hk kl)).trans
      ⟨fun bound lt => bound (moveLt.mp lt),fun bound lt => bound (moveLt.mpr lt)⟩)

#print axioms branch_height_cut
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
