import BranchResidualPin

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

/-- An allowance makes up for replacing a reading on every
    subsequent task exactly when it suffices for the task of
    recovering that reading. The reverse test uses zero extra depth. -/
theorem branch_residual_replace (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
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
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let together := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ U, level m S U ∧ ∀ G, binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → finds m S (V G) → V G U
    let after := fun d R m S V Y c =>
      ∃ Z, fits d R c Z ∧ visible d R Z ∧ together d R m S V Y Z
    let pinned := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal (Y F) A
    let offsets := fun t d R m S V Y Z i =>
      ∀ k c h a, rpow_at Q e o t k c → IntrinsicSum Q i k h → rpow_at Q e o t h a →
        after d R m S V Z c → after d R m S V Y a
    let replaces := fun t d R Y Z i =>
      ∀ j m, rpow_at Q e o t j m → ∀ S, SameViews Q S →
        ∀ V, legal d R m S V → offsets t d R m S V Y Z i
    ∀ t i b, IntrinsicSum Q e e t → rpow_at Q e o t i b →
      ∀ d R Y j m, rpow_at Q e o t j m → ∀ Z, fits d R m Z → visible d R Z →
        (replaces t d R Y Z i ↔ after d R m Q (pinned Z) Y b) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro fits visible together after pinned offsets replaces
  intro t i b two power d R Y j m size Z fit see
  constructor
  · intro all
    have pin := branch_residual_pin w ee t j m two size d R Z fit see
    exact all j m size Q (views_self Q) _ pin.1 o e i b
      (rpow_zero (an_sum_axis w am_unit am_unit two))
      (an_swap w (((an_group w).reversible.toProbeSum.zero (ra_origin w) i).1)) power pin.2
  intro hit _ l _ S _ V _ k c h a pk sum ph
  obtain ⟨_,pack,left,right,pair,_⟩ := branch_span_product w ee back face sq miss turn
    t i b k c h a two power pk sum ph
  exact branch_residual_compose Q e o b c a pack left right pair d R l S V m Y Z fit hit

#print axioms branch_residual_replace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
