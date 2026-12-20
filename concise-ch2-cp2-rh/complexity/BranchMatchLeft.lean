import BranchMatchImage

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

/-- If the first factor is outside the fixed live case,
    its matching relation on either collection is fixed by a
    definite test of the row and the origin at the middle. -/
theorem branch_match_left (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let kindBit := fun I : X → Prop =>
      (∀ i j, sameKind i j → (I i ↔ I j)) ∧ ∀ i, I i ∨ ¬ I i
    ∀ d R W, poolImage d R W ∨ steady d R W →
      ∀ C, batch d R C → ∃ I, kindBit I ∧
      ∀ F, C F → ∀ i z, move (W F) i z ↔ I i ∧ Origin Q z := by
  intro equal move stage level finds stream sparse raw flip poolImage
  intro sameKind fixedSide blocked flat batch steady kindBit
  intro d R W form C group
  rcases form with pool|other
  · have test := branch_match_image w ee d R W pool
    rcases group with no|many
    · exact ⟨fun _ => Q e e,⟨fun _ _ _ => Iff.rfl,fun _ => .inl ee⟩,
        fun F f i z => ((test F).1 (no F f) i z).trans ⟨fun y => ⟨ee,y⟩,fun h => h.2⟩⟩
    refine ⟨Origin Q,⟨fun _ _ x => x,?_⟩,fun F f =>
      (test F).2 (many F f).1 (many F f).2⟩
    intro i
    rcases ag_classify w i with blank|⟨k,p⟩
    · exact .inl blank
    exact .inr (fun h => h k p)
  obtain ⟨S,side,eq⟩ := other C group
  rcases side with none|flatS
  · refine ⟨fun _ => ¬ Q e e,⟨fun _ _ _ => Iff.rfl,fun _ => .inr (fun no => no ee)⟩,?_⟩
    intro F f i z
    exact ⟨fun row => (none.1.2.1 i z (fun k => (eq F f i k).symm.trans (row k))).elim,
      fun h => (h.1 ee).elim⟩
  obtain ⟨silent,test⟩ := branch_match_thin w ee S flatS
  refine ⟨fun i => ∀ j, ¬ S i j,⟨?_,?_⟩,?_⟩
  · intro i j kind
    exact ⟨fun a k p => a k ((flatS.1 i k j k kind Iff.rfl).mpr p),
      fun b k p => b k ((flatS.1 i k j k kind Iff.rfl).mp p)⟩
  · intro i
    rcases test i with x|⟨k,p⟩
    · exact .inl x
    exact .inr (fun h => h k p)
  intro F f i z
  constructor
  · intro row
    have moved : move S i z := fun j => (eq F f i j).symm.trans (row j)
    have zero := silent i z moved
    exact ⟨fun j h => zero j ((moved j).mp h),zero⟩
  rintro ⟨no,zero⟩ j
  exact ⟨fun h => (no j ((eq F f i j).mp h)).elim,fun h => (zero j h).elim⟩

#print axioms branch_match_left
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
