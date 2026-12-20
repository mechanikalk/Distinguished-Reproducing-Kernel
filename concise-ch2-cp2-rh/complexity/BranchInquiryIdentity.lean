import BranchInquiryZero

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

/-- Ask for a marked parent. Each supplied candidate
    needs just one split. Construction distinguishes different
    singletons, while decision distinguishes each from empty. -/
theorem branch_inquiry_identity (Q : X → X → Prop) (e o : X) (ee : Q e e) :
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
    let off := fun _ : X → X → Prop => ¬ Q e e
    let point := fun A => fun V => equal A V
    let readsParents := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) =>
      (∀ B, J B → (∀ F, C F → B F ∨ ¬ B F) ∧ ∃ A, level d R A ∧
        ∀ F G, C F → C G → (F A ↔ G A) → (B F ↔ B G)) ∧
      ∀ A, level d R A → ∃ B, J B ∧ ∀ F, C F → (B F ↔ F A)
    let inquiries := fun (C : ((X → X → Prop) → Prop) → Prop)
        (J : (((X → X → Prop) → Prop) → Prop) → Prop) h V =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j B Y Z W, rc_count Q e o i → IntrinsicSum Q i e j → J B → P i Y → P i Z →
          (∀ F, C F → (B F → equal (W F) (Y F)) ∧ (¬ B F → equal (W F) (Z F))) →
          P j W) → P h V
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let delivers := fun C J h L => ∃ V, inquiries C J h V ∧ ∀ F, C F → agreeable L F (V F)
    let apartOff := fun d R L =>
      ∀ A, level d R A → ∀ T, agreeable L off T → ¬ agreeable L (point A) T
    let apartPoints := fun d R L =>
      ∀ A B, level d R A → level d R B → ∀ T,
        agreeable L (point A) T → agreeable L (point B) T → equal A B
    let markedBit := fun (B : ((X → X → Prop) → Prop) → Prop) F (U : X → X → Prop) =>
      U e e ↔ B F
    let candidate := fun m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      level m S T ∧ (finds m S (V F) → V F T)
    let verification := fun C J h m S
        (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
      ∀ T, level m S T → delivers C J h (markedBit (fun F => V F T))
    let identityTask := fun (F : (X → X → Prop) → Prop) => F
    ∀ d R C J, (∀ F, C F → binary d R F) → readsParents d R C J →
      legal d R d R identityTask ∧
      (∀ h, rc_count Q e o h → ¬ SameRow Q h o → verification C J h d R identityTask) ∧
      apartPoints d R (candidate d R identityTask) ∧
      apartOff d R (markedBit (fun F => finds d R (identityTask F))) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro off point readsParents inquiries agreeable delivers apartOff apartPoints markedBit candidate
  intro verification identityTask
  intro d R C J inputs tests
  refine ⟨⟨fun _ f => ⟨fun A B _ eq => f.1 A B eq,f.2⟩,fun _ _ _ _ eq => eq⟩,?_,?_,
    (branch_inquiry_bit Q e o ee d R C).2.2⟩
  · intro h hh nonzero A a
    rcases rc_cases hh with zero|⟨k,hk,step⟩
    · exact (nonzero zero).elim
    obtain ⟨B,test,read⟩ := tests.2 A a
    let Z := fun (F : (X → X → Prop) → Prop) (_ _ : X) => F A
    refine ⟨Z,?_,fun _ _ _ eq => (eq e e).symm⟩
    intro P leaf split
    refine split k h B (fun _ _ _ => Q e e) (fun _ _ _ => ¬ Q e e) Z hk step test
      (leaf _ _ hk) (leaf _ _ hk) ?_
    intro F f
    exact ⟨fun yes _ _ => ⟨fun _ => ee,fun _ => (read F f).mp yes⟩,
      fun no _ _ => ⟨fun p => (no ((read F f).mpr p)).elim,fun p => (p ee).elim⟩⟩
  intro A B a b T left right
  have l : equal A T := (left T (fun _ _ => Iff.rfl)).2 ⟨A,a,fun _ _ => Iff.rfl⟩
  have r : equal B T := (right T (fun _ _ => Iff.rfl)).2 ⟨B,b,fun _ _ => Iff.rfl⟩
  exact fun i j => (l i j).trans (r i j).symm

#print axioms branch_inquiry_identity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
