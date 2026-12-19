import BranchReadEmpty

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

/-- Eliminate the products from a walk only after establishing
    the meaning of each read from the product on that subtree. -/
theorem branch_walk_reads (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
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
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let emptyOn := fun k S (B : ((X → X → Prop) → Prop) → Prop) =>
      ∀ F, binary k S F → (B F ∨ ¬ B F) ∧
        (B F ↔ ¬ finds k S F) ∧ (¬ B F ↔ finds k S F)
    let driven := fun n d R Y H =>
      ∀ P : X → X → (X → X → Prop) →
          (((X → X → Prop) → Prop) → X → X → Prop) →
          (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop,
        (∀ j k A, SameRow Q j o → SameRow Q k e → SameViews Q A →
          P j k A (fun _ => A) (fun _ _ => ¬ Q e e)) →
        (∀ i j k l A S T B V W J L,
          rc_count Q e o i → IntrinsicSum Q i e j → rc_count Q e o k → IntrinsicSum Q k k l →
          SameViews Q A → root A S → root A T → ¬ equal S T →
          emptyOn k S B → P i k S V J → P i k T W L →
          P j l A (fun F => choose (B F) (W F) (V F))
            (fun F U => level k S U ∨ (B F ∧ L F U) ∨ (¬ B F ∧ J F U))) →
        P n d R Y H
    ∀ t, IntrinsicSum Q e e t → ∀ n d R M Y H, walk t n d R M Y H → driven n d R Y H := by
  intro equal move stage level stable binary root marks choose query walk finds emptyOn driven
  intro t two n d R M Y H tree
  have both : walk t n d R M Y H ∧ driven n d R Y H := by
    refine tree (fun j k A B V J => walk t j k A B V J ∧ driven j k A V J) ?_ ?_
    · intro j k A D jo ke a g
      exact ⟨fun _ leaf _ => leaf _ _ _ D jo ke a g,fun _ leaf _ => leaf _ _ _ jo ke a⟩
    intro i j k l A S T B C V W J L hi ij hk kk a s z diff left right
    have tag := (branch_walk_product w ee t two i k S B V J left.1).2.2
    have test := branch_read_empty w ee back face sq miss t two k S B tag
    exact ⟨fun P leaf fork => fork i j k l A S T B C V W J L hi ij hk kk a s z diff
      (left.1 P leaf fork) (right.1 P leaf fork),
      fun P leaf fork => fork i j k l A S T _ V W J L hi ij hk kk a s z diff test
        (left.2 P leaf fork) (right.2 P leaf fork)⟩
  exact both.2

#print axioms branch_walk_reads
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
