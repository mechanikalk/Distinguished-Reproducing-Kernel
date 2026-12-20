import BranchSpanRows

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

/-- Turn the separate lists at every value of the first reading
    into one second reading. Even when names differ, agreeing
    entries of the two readings must return the same candidate. -/
theorem branch_span_patch (w : rw_marked Q e o f M D P) (ee : Q e e) :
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
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let restricted := fun (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y : (((X → X → Prop) → Prop) → X → X → Prop)) A F U =>
      equal A (Y F) ∧ V F U
    let together := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop)))
        (Y Z : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F, binary d R F → ∃ U, level m S U ∧ ∀ G, binary d R G →
        equal (Y F) (Y G) → equal (Z F) (Z G) → finds m S (V G) → V G U
    let after := fun d R m S V Y c =>
      ∃ Z, fits d R c Z ∧ visible d R Z ∧ together d R m S V Y Z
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
    ∀ t i b, IntrinsicSum Q e e t → rpow_at Q e o t i b →
      ∀ d R m S V, legal d R m S V →
        ∀ Y, fits d R b Y → visible d R Y →
        ∀ c pick, rule c pick →
          (∀ A, level b Q A → coversAt d R m S (restricted V Y A) c) →
            after d R m S V Y c := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds fits visible
  intro restricted together after coherent listing coversAt rule
  intro t i b two power d R m S V ok Y fit seen c pick select cover
  obtain ⟨H,row,same⟩ := branch_span_rows w ee t i b two power d R m S V ok Y c cover
  have law := branch_span_mask w ee d R m S V ok b Y fit seen
  let B := fun (F : (X → X → Prop) → Prop) T =>
    level c Q T ∧ restricted V Y (Y F) F (H (Y F) T)
  have test (F : (X → X → Prop) → Prop) (f : binary d R F) :=
    branch_slot_read Q e o d R m S _ (law _ (fit F f)).1 c _ (row _ (fit F f))
  have decision (F : (X → X → Prop) → Prop) (f : binary d R F) : binary c Q (B F) :=
    (test F f).1.1 F f
  let Z := fun F => pick Q (B F)
  have chosen (F : (X → X → Prop) → Prop) (f : binary d R F) :=
    select Q _ (views_self Q) (decision F f)
  have agree (F G : (X → X → Prop) → Prop) (f : binary d R F) (g : binary d R G)
      (eq : equal (Y F) (Y G)) (T U : X → X → Prop) (tu : equal T U) :
      equal (H (Y F) T) (H (Y G) U) := by
    have a := same _ _ (fit F f) (fit G g) eq T
    have l := (row _ (fit G g)).1 T U tu
    exact fun x y => (a x y).trans (l x y)
  refine ⟨Z,fun F f => (chosen F f).1,?_,?_⟩
  · intro F G f g original
    refine (chosen F f).2.2 Q _ (fun _ _ => Iff.rfl) (decision G g) ?_
    intro T u
    have a := (row _ (fit F f)).2.1 T u
    have p := (ok.2 F G f g original _ a).trans
      ((ok.1 G g).1 _ _ a (agree F G f g (seen F G f g original) T T (fun _ _ => Iff.rfl)))
    exact ⟨fun q => ⟨u,fun _ _ => Iff.rfl,p.mp q.2.2⟩,
      fun q => ⟨u,fun _ _ => Iff.rfl,p.mpr q.2.2⟩⟩
  intro F f
  have a := (row _ (fit F f)).2.1 _ (chosen F f).1
  refine ⟨_,a,?_⟩
  intro G g eq other yes
  have hit := (law _ (fit G g)).2 G g
  have pass := (test G g).2 G g
  have found := (chosen G g).2.1.mpr (pass.mpr (hit.mpr ⟨fun _ _ => Iff.rfl,yes⟩))
  exact ((ok.1 G g).1 _ _ a (agree F G f g eq _ _ other)).mpr found.2.2

#print axioms branch_span_patch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
