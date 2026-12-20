import BranchInquiryLabels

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

/-- For an arbitrary legal task, choose the candidate
    on one input. It still works on every input with the same
    marks. The two verdicts also respect agreement. -/
theorem branch_inquiry_answers (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let agreeable := fun (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      ∀ U, equal T U → L F U
    let soluble := fun d R (L : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) =>
      ∀ F, binary d R F → ∃ T, ∀ G, binary d R G → sameOn d R F G → agreeable L G T
    let markedBit := fun (B : ((X → X → Prop) → Prop) → Prop) F (U : X → X → Prop) =>
      U e e ↔ B F
    let candidate := fun m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) F T =>
      level m S T ∧ (finds m S (V F) → V F T)
    ∀ t a m, IntrinsicSum Q e e t → rpow_at Q e o t a m →
      ∀ S, SameViews Q S → ∀ d R V, legal d R m S V →
        soluble d R (candidate m S V) ∧
        soluble d R (markedBit (fun F => finds m S (V F))) ∧
        ∀ T, level m S T → soluble d R (markedBit (fun F => V F T)) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro agreeable soluble markedBit candidate
  intro t a m two power S s d R V ok
  obtain ⟨pick,select⟩ := branch_uniform_choice w ee back face sq miss turn t a m two power
  obtain ⟨decide,check⟩ := branch_height_definite Q e o ee d R m S s pick select V ok
  have bit (B : ((X → X → Prop) → Prop) → Prop)
      (definite : (∀ F, binary d R F → B F ∨ ¬ B F) ∧
        ∀ F G, binary d R F → binary d R G → sameOn d R F G → (B F ↔ B G)) :
      soluble d R (markedBit B) := by
    intro F f
    exact ⟨fun _ _ => B F,fun G g same U eq => (eq e e).symm.trans (definite.2 F G f g same)⟩
  refine ⟨?_,bit _ decide,fun T u => bit _ (check T u)⟩
  intro F f
  obtain ⟨restricted,find,_⟩ := branch_fiber_restrict Q e o d R m S V
  obtain ⟨b,hit,_⟩ := select S _ s ((restricted.mp ok).1 F f)
  refine ⟨pick S (fun A => level m S A ∧ V F A),?_⟩
  intro G g same U eq
  refine ⟨branch_change Q e o m S _ U b eq,?_⟩
  intro yes
  have found := (hit.mpr ((find F).mp ((decide.2 F G f g same).mpr yes))).2
  exact ((ok.1 G g).1 _ _ b eq).mp ((ok.2 F G f g same _ b).mp found)

#print axioms branch_inquiry_answers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
