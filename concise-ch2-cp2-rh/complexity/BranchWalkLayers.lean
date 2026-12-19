import BranchBundleSupport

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

/-- Every product in the walk is obtained in one layer per split.
    Keep the ambient family fixed when passing to either child. -/
theorem branch_walk_layers (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let marks := fun t i A => SameViews Q A ∧ ∃ a, move A e a ∧ rpow_at Q e o t i a
    let choose := fun (p : Prop) (U V : X → X → Prop) i j => (p ∧ U i j) ∨ (¬ p ∧ V i j)
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let walk := fun t n d R M Y H =>
      ∀ P : X → X → (X → X → Prop) →
          (((X → X → Prop) → Prop) → X → X → Prop) →
          (((X → X → Prop) → Prop) → X → X → Prop) →
          (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
        (∀ j k A D, SameRow Q j o → SameRow Q k e → SameViews Q A → marks t e D →
          P j k A (fun F => choose (F A) D Q) (fun _ => A) (fun _ _ => ¬ Q e e)) →
        (∀ i j k l A S T B C V W J L,
          rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
          SameViews Q A → root A S → root A T → ¬ equal S T →
          P i k S B V J → P i k T C W L →
          P j l A (fun F => ReadThrough Q (B F) (C F))
            (fun F => choose (query Q e e (B F)) (W F) (V F))
            (fun F U => level k S U ∨
              (query Q e e (B F) ∧ L F U) ∨ (¬ query Q e e (B F) ∧ J F U))) →
        P n d R M Y H
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let initial := fun d R W => ∃ A, level d R A ∧ fixedAt d R W A
    let combines := fun d R (Y Z V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → equal (V F) (V G)
    let layers := fun d R h W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i Y, SameRow Q i o → initial d R Y → P i Y) →
        (∀ i j Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          combines d R Y Z V → P i Y → P i Z → P j V) → P h W
    ∀ t n d R M Y H, walk t n d R M Y H → layers d R n M := by
  intro equal move stage level stable binary root marks choose query walk fixedAt initial combines layers
  intro t n d R M Y H tree
  refine tree (fun i k A B _ _ => ∀ d' R', (∀ U, level k A U → level d' R' U) →
    layers d' R' i B) ?_ ?_ d R (fun _ u => u)
  · intro j k A D zero ke a _ d' R' inside P leaf _
    have here := (branch_leaf_row w ee k ke A a A).mpr (fun _ _ => Iff.rfl)
    refine leaf j (fun F => choose (F A) D Q) zero ⟨A,inside A here,?_⟩
    intro F G _ _ same
    exact (branch_gate X (F A) (G A) D Q D Q).2.2 same
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
  intro i j k l A S T B C _ _ _ _ hi step hk kk a s t' apart left right d' R' inside P leaf join
  have split := branch_two_halves w ee k l hk kk A S T a s t' apart
  have first := left d' R' (fun U u => inside U ((split U).1.mpr (.inl u)))
  have second := right d' R' (fun U u => inside U ((split U).1.mpr (.inr u)))
  refine join i j B C (fun F => ReadThrough Q (B F) (C F)) hi step ?_
    (first P leaf join) (second P leaf join)
  exact fun _ _ _ _ b c => branch_product_congr (Q:=Q) b c

#print axioms branch_walk_layers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
