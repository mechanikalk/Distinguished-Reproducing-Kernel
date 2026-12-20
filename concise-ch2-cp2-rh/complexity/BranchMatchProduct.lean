import BranchMatchRight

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

/-- When the left factor cannot move a live row,
    any surviving entry factors into tests of its two endpoints.
    A fixed live left factor transports the right factor instead. -/
theorem branch_match_product (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let stream := fun d R (lift : (X → X → Prop) → X → X → Prop)
        (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ lift A i j
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let flip := fun (A : X → X → Prop) i j => A j i
    let poolImage := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∃ lift, (∀ A, level d R A → SameViews Q (lift A)) ∧
        (∀ A B, level d R A → level d R B → equal (lift A) (lift B) → equal A B) ∧
        ∀ F, equal (W F) (stream d R lift F)) ∧
      ∀ i j, ∃ x y, ∀ F, W F i j ↔ raw d R F x y
    let fixedLive := fun W : ((X → X → Prop) → Prop) → X → X → Prop =>
      ∃ S, SameViews Q S ∧ ∀ F, equal (W F) S
    let sameKind := fun i j => Origin Q i ↔ Origin Q j
    let fixedSide := fun B : X → X → Prop =>
      (∀ i j, SameRow Q i j → ∀ k, B i k ↔ B j k) ∧ (∀ i j, ¬ move B i j) ∧
      ∀ i j k, Origin Q i → sameKind j k → (B i j ↔ B i k)
    let blocked := fun B => fixedSide B ∧ fixedSide (flip B) ∧ ∀ i j, B i j ∨ ¬ B i j
    let flat := fun S : X → X → Prop =>
      (∀ i j k l, sameKind i k → sameKind j l → (S i j ↔ S k l)) ∧ ∀ i j, S i j ∨ ¬ S i j
    let batch := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, C F → ¬ finds d R F) ∨ (∀ F, C F → finds d R F ∧ ¬ sparse d R F)
    let steady := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ C, batch d R C → ∃ S, (blocked S ∨ flat S) ∧ ∀ F, C F → equal (W F) S
    let matchForm := fun d R W => fixedLive W ∨ poolImage d R W ∨ steady d R W
    ∀ d R U V, matchForm d R U → matchForm d R V →
      matchForm d R (fun F => ReadThrough Q (U F) (V F)) := by
  intro equal move stage level finds stream sparse raw flip poolImage
  intro fixedLive sameKind fixedSide blocked flat batch steady matchForm
  intro d R U V left right
  rcases left with live|other
  · rcases right with ⟨B,b,h⟩|pool|steadyV
    · obtain ⟨A,a,g⟩ := live
      exact .inl ⟨_,views_product w.1 a b,fun F => branch_product_congr (g F) (h F)⟩
    · exact .inr (.inl (branch_pool_shift w ee d R U V live pool))
    refine .inr (.inr ?_)
    intro C group
    obtain ⟨A,a,g⟩ := live
    obtain ⟨B,b,h⟩ := steadyV C group
    rcases b with same|fixed
    · exact ⟨_,.inl (branch_match_shift w A B a same),
        fun F f => branch_product_congr (g F) (h F f)⟩
    exact ⟨B,.inr fixed,fun F f i j => (branch_product_congr (Q:=Q) (g F) (h F f) i j).trans
      (branch_match_transport w A B a fixed i j)⟩
  refine .inr (.inr ?_)
  intro C group
  obtain ⟨I,a,moveI⟩ := branch_match_left w ee d R U other C group
  obtain ⟨J,b,readJ⟩ := branch_match_right w ee d R V right C group
  refine ⟨fun i j => I i ∧ J j,.inr ⟨?_,?_⟩,?_⟩
  · intro i j k l x y
    exact ⟨fun p => ⟨(a.1 i k x).mp p.1,(b.1 j l y).mp p.2⟩,
      fun p => ⟨(a.1 i k x).mpr p.1,(b.1 j l y).mpr p.2⟩⟩
  · intro i j
    rcases a.2 i with x|no
    · rcases b.2 j with y|miss
      · exact .inl ⟨x,y⟩
      exact .inr (fun p => miss p.2)
    exact .inr (fun p => no p.1)
  intro F f i j
  constructor
  · rintro ⟨z,row,p⟩
    obtain ⟨x,y⟩ := (moveI F f i z).mp row
    exact ⟨x,(readJ F f z y j).mp p⟩
  rintro ⟨x,y⟩
  exact ⟨o,(moveI F f i o).mpr ⟨x,ra_origin w⟩,(readJ F f o (ra_origin w) j).mpr y⟩

#print axioms branch_match_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
