import BranchMatchLeft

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

/-- On each collection the second factor has a fixed
    answer on every origin row, determined by the kind of column. -/
theorem branch_match_right (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let kindBit := fun I : X → Prop =>
      (∀ i j, sameKind i j → (I i ↔ I j)) ∧ ∀ i, I i ∨ ¬ I i
    ∀ d R W, matchForm d R W →
      ∀ C, batch d R C → ∃ I, kindBit I ∧
      ∀ F, C F → ∀ z, Origin Q z → ∀ j, W F z j ↔ I j := by
  intro equal move stage level finds stream sparse raw flip poolImage
  intro fixedLive sameKind fixedSide blocked flat batch steady matchForm kindBit
  intro d R W form C group
  rcases form with constant|pool|other
  · refine ⟨fun _ => ¬ Q e e,⟨fun _ _ _ => Iff.rfl,fun _ => .inr (fun no => no ee)⟩,?_⟩
    intro F f z zero j
    refine ⟨?_,fun h => (h ee).elim⟩
    intro hit
    obtain ⟨k,p⟩ := branch_pool_row Q e o d R W (.inl constant) F z j hit
    exact (zero k p).elim
  · refine ⟨fun _ => ¬ Q e e,⟨fun _ _ _ => Iff.rfl,fun _ => .inr (fun no => no ee)⟩,?_⟩
    intro F f z zero j
    refine ⟨?_,fun h => (h ee).elim⟩
    intro hit
    obtain ⟨k,p⟩ := branch_pool_row Q e o d R W (.inr pool) F z j hit
    exact (zero k p).elim
  obtain ⟨S,side,eq⟩ := other C group
  have origin := ra_origin w
  rcases side with b|b
  · refine ⟨S o,⟨fun i j => b.1.2.2 o i j origin,b.2.2 o⟩,?_⟩
    intro F f z zero j
    exact (eq F f z j).trans (b.1.1 z o (fun k =>
      ⟨fun h => (zero k h).elim,fun h => (origin k h).elim⟩) j)
  refine ⟨S o,⟨fun i j => b.1 o i o j Iff.rfl,b.2 o⟩,?_⟩
  intro F f z zero j
  exact (eq F f z j).trans (b.1 z j o j ⟨fun _ => origin,fun _ => zero⟩ Iff.rfl)

#print axioms branch_match_right
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
