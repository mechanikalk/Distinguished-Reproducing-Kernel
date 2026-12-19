import BranchSupportCount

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

/-- A product with one factor per parent reading uses one fewer
    binary joins than factors when the factor count is positive.
    The first product has a constant unit on the left. -/
theorem branch_factor_count (w : rw_marked Q e o f M D P) :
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
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let built := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ T, SameViews Q T → P (fun _ => T)) →
        (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
          P (fun F => choose (F A) U V)) →
        (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
    let factors := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i, SameRow Q i o → P i (fun _ => Q)) →
        (∀ i j A U Y, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → SameViews Q U → P i Y →
          P j (fun F => ReadThrough Q (Y F) (choose (F A) U Q))) → P h W
    ∀ d R h W, factors d R h W → built d R W ∧
      (SameRow Q h o → ∀ F G, binary d R F → binary d R G → equal (W F) (W G)) ∧
      ∀ k, rc_count Q e o k → IntrinsicSum Q k e h → joins d R k (initial d R) W := by
  intro equal move stage level stable binary fixedAt initial derives put combines joins
  intro choose built factors d R h W path
  refine path (fun i Y => built d R Y ∧
    (SameRow Q i o → ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G)) ∧
    ∀ k, rc_count Q e o k → IntrinsicSum Q k e i → joins d R k (initial d R) Y) ?_ ?_
  · intro i zero
    exact ⟨fun _ base _ _ => base Q (views_self Q),fun _ _ _ _ _ _ _ => Iff.rfl,
      fun _ hk step => (roc_live w hk step zero).elim⟩
  intro i j A D W hi step a v old
  let Z := fun F : (X → X → Prop) → Prop => choose (F A) D Q
  let V := fun F => ReadThrough Q (W F) (Z F)
  have localZ : fixedAt d R Z A := fun F G _ _ same =>
    (branch_gate X (F A) (G A) D Q D Q).2.2 same (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
  have pair : combines d R W Z V := fun _ _ _ _ left right =>
    branch_product_congr (Q:=Q) left right
  refine ⟨?_,fun zero => (roc_live w hi step zero).elim,?_⟩
  · intro P base cell combine
    exact combine W Z (old.1 P base cell combine) (cell A D Q a v (views_self Q))
  intro k hk kj
  rcases rc_cases hi with zero|⟨p,hp,pi⟩
  · have base : initial d R V :=
      ⟨A,a,fun F G f g bit =>
        pair F G f g (old.2.1 zero F G f g) (localZ F G f g bit)⟩
    exact fun _ leaf _ => leaf k _ V (am_trans (rc_injective w kj step am_refl) zero) base
  have right : joins d R o (initial d R) Z :=
    fun _ leaf _ => leaf o _ Z am_refl ⟨A,a,localZ⟩
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  obtain ⟨q,_,qj,seq⟩ := branch_join_two w d R (initial d R) p o i e j hp (rc_null am_refl)
    pi oe step W Z V (old.2.2 p hp pi) right pair
  exact branch_join_row w d R q _ V seq k (rc_injective w qj kj am_refl)


#print axioms branch_factor_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
