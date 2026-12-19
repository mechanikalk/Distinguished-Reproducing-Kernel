import BranchJoinRow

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

/-- Run two constructions and join their results. When the
    two starting counts are written as successors of the numbers
    of joins, the resulting successor is exactly their sum. -/
theorem branch_join_two (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let put := fun d R (L : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V W =>
      L W ∨ derives d R V W
    let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let joins := fun d R k L W =>
      ∀ P : X → ((((X → X → Prop) → Prop) → X → X → Prop) → Prop) → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) V, SameRow Q i o → S V → P i S V) →
        (∀ i j (S : (((X → X → Prop) → Prop) → X → X → Prop) → Prop) Y Z V U,
          rc_count Q e o i → IntrinsicSum Q i e j →
          S Y → S Z → combines d R Y Z V → P i (put d R S V) U → P j S U) →
        P k L W
    ∀ d R L p q a b m, rc_count Q e o p → rc_count Q e o q →
      IntrinsicSum Q p e a → IntrinsicSum Q q e b → IntrinsicSum Q a b m →
      ∀ Y Z V, joins d R p L Y → joins d R q L Z → combines d R Y Z V →
        ∃ j, rc_count Q e o j ∧ IntrinsicSum Q j e m ∧ joins d R j L V := by
  intro equal move stage level stable binary derives put combines joins d R L p q a b m hp hq pa qb ab
  intro Y Z V left right law
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have hz : rc_count Q e o o := rc_null am_refl
  have he := rc_succ hz oe
  have final (S : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (inc : ∀ U, L U → S U) (y : S Y) : joins d R b S V := by
    have last (T : ((((X → X → Prop) → Prop) → X → X → Prop) → Prop)) (big : ∀ U, S U → T U) (z : T Z) : joins d R e T V := by
      intro P base add
      exact add o e T Y Z V V hz oe (big Y y) z law
        (base o _ V am_refl (.inr (fun _ _ _ _ eq => eq)))
    obtain ⟨i,eq,run⟩ := branch_join_append w d R q L Z right S e V inc he last
    have same : SameRow Q i b := by
      have bj : IntrinsicSum Q q e i := an_swap w eq
      exact (an_group w).single bj qb
    exact branch_join_row w d R i S V run b same
  obtain ⟨j,plus,out⟩ := branch_join_append w d R p L Y left L b V
    (fun _ u => u) (rc_succ hq qb) final
  exact ⟨j,branch_add w (rc_succ hq qb) hp plus,(rc_add_step w pa plus).mp (an_swap w ab),out⟩

#print axioms branch_join_two
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
