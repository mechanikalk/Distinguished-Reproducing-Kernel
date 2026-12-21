import BranchFootScore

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

/-- The decision, each proposed answer and the validity of each
    possible default give definite questions on the records. -/
theorem branch_foot_valid (w : rw_marked Q e o f M D P) (ee : Q e e)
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
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let oneSource := fun d R F => binary d R F ∧ ∃ T, appears d R F T
    let respectsMarks := fun d R (B : ((X → X → Prop) → Prop) → Prop) =>
      (∀ F, oneSource d R F → B F ∨ ¬ B F) ∧
      ∀ F G, oneSource d R F → oneSource d R G → sameOn d R F G → (B F ↔ B G)
    let fitsDefault := fun m S (V : ((X → X → Prop) → Prop) → (X → X → Prop) → Prop) T F =>
      finds m S (V F) → V F T
    ∀ t a m, IntrinsicSum Q e e t → rpow_at Q e o t a m →
      ∀ S, SameViews Q S → ∀ d R V, legal d R m S V →
        respectsMarks d R (fun F => finds m S (V F)) ∧
        ∀ T, level m S T → respectsMarks d R (fun F => V F T) ∧
          respectsMarks d R (fitsDefault m S V T) := by
  intro equal move stage level stable binary sameOn admissibleAnswers legal finds
  intro blank named contact appears oneSource respectsMarks fitsDefault
  intro t a m two power S s d R V ok
  obtain ⟨pick,select⟩ := branch_uniform_choice w ee back face sq miss turn t a m two power
  obtain ⟨bit,check⟩ := branch_height_definite Q e o ee d R m S s pick select V ok
  refine ⟨⟨fun F f => bit.1 F f.1,fun F G f g => bit.2 F G f.1 g.1⟩,?_⟩
  intro T u
  have test := check T u
  refine ⟨⟨fun F f => test.1 F f.1,fun F G f g => test.2 F G f.1 g.1⟩,?_,?_⟩
  · intro F f
    rcases bit.1 F f.1 with hit|no
    · rcases test.1 F f.1 with yes|missed
      · exact .inl (fun _ => yes)
      exact .inr (fun p => missed (p hit))
    exact .inl (fun p => (no p).elim)
  intro F G f g same
  have b := bit.2 F G f.1 g.1 same
  have c := test.2 F G f.1 g.1 same
  exact ⟨fun good h => c.mp (good (b.mpr h)),fun good h => c.mpr (good (b.mp h))⟩

#print axioms branch_foot_valid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
