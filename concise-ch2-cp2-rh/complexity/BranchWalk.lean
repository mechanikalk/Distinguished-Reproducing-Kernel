import BranchQuestionDepth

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

/-- Build a product in each subtree. Its unit reading in the first
    subtree directs the continuation. Record the parent factors of
    the requested products on the actual path. -/
theorem branch_walk (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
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
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∃ M Y H, walk t n d R M Y H := by
  intro equal move stage level root marks choose query walk t n d two power
  obtain ⟨D,tag⟩ := (branch_marks w ee t two).2.1
  refine rpow_induct power (fun i k => ∀ A, SameViews Q A → ∃ M Y H, walk t i k A M Y H) ?_ ?_
  · intro j k jo ke A a
    exact ⟨fun F => choose (F A) D Q,fun _ => A,fun _ _ => ¬ Q e e,
      fun _ leaf _ => leaf j k A D jo ke a tag⟩
  intro i j k l pk ih step prod A a
  obtain ⟨lift,up,_⟩ := branch_orientation w ee face turn
  have s := up A a
  let T := ReadThrough Q (lift A) (Links K)
  obtain ⟨other,diff⟩ := branch_exchange w ee face sq miss _ s.1
  have z : root A T := ⟨other.1,fun x y => (other.2 x y).trans (s.2 x y)⟩
  obtain ⟨B,V,J,left⟩ := ih _ s.1
  obtain ⟨C,W,L,right⟩ := ih _ z.1
  have kk := ad_right w (an_group w) two am_one_left am_one_left prod
  refine ⟨fun F => ReadThrough Q (B F) (C F),
    fun F => choose (query Q e e (B F)) (W F) (V F),
    fun F U => level k (lift A) U ∨
      (query Q e e (B F) ∧ L F U) ∨ (¬ query Q e e (B F) ∧ J F U),?_⟩
  intro P leaf fork
  exact fork i j k l A _ T B C V W J L (rpow_count pk) step (branch_power_cancel w two pk).1
    kk a s z diff (left P leaf fork) (right P leaf fork)

#print axioms branch_walk
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
