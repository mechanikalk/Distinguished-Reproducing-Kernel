import BranchInquiryTransfer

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

/-- At zero splits all supplied verdicts are constant
    throughout the domain. One output chosen at the empty
    input therefore serves on every input. -/
theorem branch_inquiry_zero (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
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
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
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
    let markedBit := fun (B : ((X → X → Prop) → Prop) → Prop) F (U : X → X → Prop) =>
      U e e ↔ B F
    let candidate := fun m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      level m S T ∧ (finds m S (V F) → V F T)
    let verification := fun C J h m S
        (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
      ∀ T, level m S T → delivers C J h (markedBit (fun F => V F T))
    let construction := fun C J h m S V => delivers C J h (candidate m S V)
    let decision := fun C J h m S V => delivers C J h (markedBit (fun F => finds m S (V F)))
    let tasks := fun t d R
        (P : X → (X → X → Prop) → (((X → X → Prop) → Prop) → (X → X → Prop) → Prop) → Prop) =>
      ∀ a m, rpow_at Q e o t a m → ∀ S, SameViews Q S → ∀ V, legal d R m S V → P m S V
    ∀ t, IntrinsicSum Q e e t → ∀ d R C J, basic d R C → (∀ F, C F → binary d R F) →
      ∀ h, SameRow Q h o → tasks t d R (fun m S V => verification C J h m S V →
        construction C J h m S V ∧ decision C J h m S V) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro off point basic inquiries agreeable delivers markedBit candidate verification construction
  intro decision tasks
  intro t two d R C J base inputs h zero a m power S s V ok checks
  have same (F : (X → X → Prop) → Prop) (f : C F) (T : X → X → Prop) (u : level m S T) :
      V off T ↔ V F T := by
    obtain ⟨Z,path,read⟩ := checks T u
    have const : SameRow Q h o → equal (Z off) (Z F) := by
      refine path (fun j W => SameRow Q j o → equal (W off) (W F)) ?_ ?_
      · exact fun _ _ _ _ _ _ => Iff.rfl
      exact fun _ _ _ _ _ _ hi step _ _ _ _ z => (roc_live w hi step z).elim
    exact (read off base.1 _ (fun _ _ => Iff.rfl)).symm.trans
      ((const zero e e).trans (read F f _ (fun _ _ => Iff.rfl)))
  have hit (F : (X → X → Prop) → Prop) (f : C F) : finds m S (V off) ↔ finds m S (V F) := by
    constructor
    · rintro ⟨U,u,p⟩
      exact ⟨U,u,(same F f U u).mp p⟩
    rintro ⟨U,u,p⟩
    exact ⟨U,u,(same F f U u).mpr p⟩
  obtain ⟨T,label⟩ := (branch_inquiry_answers w ee back face sq miss turn t a m two power
    S s d R V ok).1 off (inputs _ base.1)
  refine ⟨⟨fun _ => T,fun _ leaf _ => leaf _ _ (rc_null zero),?_⟩,
    ⟨fun _ _ _ => finds m S (V off),fun _ leaf _ => leaf _ _ (rc_null zero),?_⟩⟩
  · intro F f U eq
    obtain ⟨u,use⟩ := label _ (inputs _ base.1) (fun _ _ => Iff.rfl) U eq
    exact ⟨u,fun p => (same F f U u).mp (use ((hit F f).mpr p))⟩
  exact fun F f _ eq => (eq e e).symm.trans (hit F f)

#print axioms branch_inquiry_zero
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
