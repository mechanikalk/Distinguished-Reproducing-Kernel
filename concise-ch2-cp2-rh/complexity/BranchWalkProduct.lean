import BranchWalk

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

/-- The product component of every such tree is made of live
    local factors. Its reading is forced independently of the order
    chosen at each fork. -/
theorem branch_walk_product (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let within := fun d i => rc_count Q e o i ∧ ¬ ro_less Q e o d i
    let built := fun d R W =>
      ∀ P : (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ T, SameViews Q T → P (fun _ => T)) →
        (∀ A U V, level d R A → SameViews Q U → SameViews Q V →
          P (fun F => choose (F A) U V)) →
        (∀ Y Z, P Y → P Z → P (fun F => ReadThrough Q (Y F) (Z F))) → P W
    let codes := fun t d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F →
        (∃ i, within d i ∧ marks t i (W F)) ∧ (finds d R F ↔ ¬ W F e e)) ∧
      ∀ A, level d R A → marks t e (W (equal A))
    ∀ t, IntrinsicSum Q e e t → ∀ n d R M Y H, walk t n d R M Y H →
      SameViews Q R ∧ built d R M ∧ codes t d R M := by
  intro equal move stage level stable binary root marks choose query walk finds within built codes
  intro t two n d R M Y H tree
  obtain ⟨zero,_,read,_⟩ := branch_marks w ee t two
  refine tree (fun _ k A B _ _ => SameViews Q A ∧ built k A B ∧ codes t k A B) ?_ ?_
  · intro _ k R G _ ke r g
    have he := (read e G g).1
    have hk := branch_count_row w he (am_rev ke)
    have below : within k e := ⟨he,fun h => ro_strict w h ke⟩
    have leaf := branch_leaf_row w ee k ke R r
    have here := (leaf R).mpr (fun _ _ => Iff.rfl)
    have gate (p : Prop) := branch_gate X p p G Q G Q
    refine ⟨r,
      (fun _ _ cell _ => cell R G Q here g.1 zero.1),?_,?_⟩
    · intro F f
      rcases f.2 R here with yes|no
      · have eq := (gate _).1 yes
        refine ⟨⟨e,below,branch_marks_move Q e o t e _ _ g (fun i j => (eq i j).symm)⟩,
          fun _ h => am_one_live w ((read e G g).2.2.1.mp ((eq e e).mp h)),fun _ => ⟨R,here,yes⟩⟩
      have eq := (gate _).2.1 no
      refine ⟨⟨o,(branch_bounds w k hk).1,
        branch_marks_move Q e o t o _ _ zero (fun i j => (eq i j).symm)⟩,?_,
        fun h => (h ((eq e e).mpr ee)).elim⟩
      rintro ⟨U,u,p⟩
      exact (no ((f.1 _ _ ((leaf U).mp u)).mpr p)).elim
    intro A a
    have eq := (gate (equal A R)).1 (fun i j => ((leaf A).mp a i j).symm)
    exact branch_marks_move Q e o t e _ _ g (fun i j => (eq i j).symm)
  intro _ _ k l A S T B C _ _ _ _ _ _ hk kk a s z diff left right
  exact ⟨a,branch_live_join w ee t k l two hk kk A S T a s z diff B C
    left.2.1 left.2.2 right.2.1 right.2.2⟩

#print axioms branch_walk_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
