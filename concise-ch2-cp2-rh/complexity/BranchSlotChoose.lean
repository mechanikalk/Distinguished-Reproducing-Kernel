import BranchSlotNecessary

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

/-- A listing gives one visible address selection on all inputs.
    Return its named candidate, including on an empty test. -/
theorem branch_slot_choose (Q : X → X → Prop) (e o : X) :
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
    let coherent := fun get : (X → X → Prop) → X → X → Prop =>
      ∀ A B, equal A B → equal (get A) (get B)
    let listing := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) b H =>
      coherent H ∧ (∀ A, level b Q A → level m S (H A)) ∧
      ∀ F, binary d R F → finds m S (V F) → ∃ A, level b Q A ∧ V F (H A)
    let coversAt := fun d R m S V b => ∃ H, listing d R m S V b H
    let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ R F, SameViews Q R → binary d R F →
        level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
        ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
    let serves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → level m S (W F) ∧ (finds m S (V F) → V F (W F))
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let derives := fun d R (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → equal (Z F) (Z G)
    let expresses := fun d R b W => ∃ Y, fits d R b Y ∧ visible d R Y ∧ derives d R Y W
    ∀ d R m S V, legal d R m S V → ∀ b, coversAt d R m S V b →
      ∀ pick, rule b pick → ∃ W, serves d R m S V W ∧ expresses d R b W := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds coherent listing
  intro coversAt rule serves fits visible derives expresses
  intro d R m S V legalV b
  rintro ⟨H,listed⟩ pick select
  let B := fun (F : (X → X → Prop) → Prop) T => level b Q T ∧ V F (H T)
  obtain ⟨reg,agree⟩ := branch_slot_read Q e o d R m S V legalV b H listed
  let Y := fun F => pick Q (B F)
  have ruleY (F : (X → X → Prop) → Prop) (f : binary d R F) :=
    select Q (B F) (views_self Q) (reg.1 F f)
  refine ⟨fun F => H (Y F),?_,Y,fun F f => (ruleY F f).1,?_,?_⟩
  · intro F f
    exact ⟨listed.2.1 _ (ruleY F f).1,
      fun yes => ((ruleY F f).2.1.mpr ((agree F f).mpr yes)).2⟩
  · intro F G f g same
    exact (ruleY F f).2.2 Q (B G) (fun _ _ => Iff.rfl) (reg.1 G g) (reg.2 F G f g same)
  exact fun _ _ _ _ eq => listed.1 _ _ eq

#print axioms branch_slot_choose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
