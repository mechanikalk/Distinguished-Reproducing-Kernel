import BranchFiberPost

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

/-- A verifier on a signal forces definite answers independent of
    representatives on the candidate level. Off the level its values
    are immaterial. Compatibility with the signal also suffices. -/
theorem branch_fiber_verify (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let visible := fun d R (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → equal (W F) (W G)
    let admissibleAnswers := fun m S (H : (X → X → Prop) → Prop) =>
      (∀ A B, level m S A → equal A B → (H A ↔ H B)) ∧
      ∀ A, level m S A → H A ∨ ¬ H A
    let legal := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → admissibleAnswers m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let preserves := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∀ F G, binary d R F → binary d R G → equal (Y F) (Y G) → sameOn m S (V F) (V G)
    let verifies := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
        ∀ F, binary d R F → ∀ T, equal (Y F) T → binary m S (check T) ∧
          ∀ A B, level m S A → equal A B → (check T A ↔ V F B)
    ∀ d R m S V Y, visible d R Y →
      (verifies d R m S V Y ↔ legal d R m S V ∧ preserves d R m S V Y) := by
  intro equal move stage level stable binary sameOn visible admissibleAnswers legal preserves
  intro verifies
  intro d R m S V Y seen
  constructor
  · rintro ⟨check,read⟩
    have keep : preserves d R m S V Y := by
      intro F G f g eq A a
      have one := (read F f _ eq).2 A A a (fun _ _ => Iff.rfl)
      have two := (read G g _ (fun _ _ => Iff.rfl)).2 A A a (fun _ _ => Iff.rfl)
      exact one.symm.trans two
    refine ⟨⟨?_,fun F G f g same => keep F G f g (seen F G f g same)⟩,keep⟩
    intro F f
    obtain ⟨ok,law⟩ := read F f _ (fun _ _ => Iff.rfl)
    constructor
    · exact fun A B a eq => (law A A a (fun _ _ => Iff.rfl)).symm.trans (law A B a eq)
    intro A a
    have pin := law A A a (fun _ _ => Iff.rfl)
    rcases ok.2 A a with y|n
    · exact .inl (pin.mp y)
    exact .inr (fun y => n (pin.mpr y))
  rintro ⟨reg,keep⟩
  let check := fun T A => ∃ G, binary d R G ∧ equal (Y G) T ∧ level m S A ∧ V G A
  refine ⟨check,?_⟩
  intro F f T eq
  have exactAt (A : X → X → Prop) (a : level m S A) : check T A ↔ V F A := by
    refine ⟨?_,fun p => ⟨F,f,eq,a,p⟩⟩
    rintro ⟨G,g,same,_,p⟩
    exact (keep G F g f (fun i j => (same i j).trans (eq i j).symm) A a).mp p
  refine ⟨⟨?_,?_⟩,fun A B a ab => (exactAt A a).trans ((reg.1 F f).1 A B a ab)⟩
  · intro A B ab
    constructor
    · rintro ⟨G,g,same,a,p⟩
      exact ⟨G,g,same,branch_change Q e o m S A B a ab,((reg.1 G g).1 A B a ab).mp p⟩
    rintro ⟨G,g,same,b,p⟩
    have ba : equal B A := fun i j => (ab i j).symm
    exact ⟨G,g,same,branch_change Q e o m S B A b ba,((reg.1 G g).1 B A b ba).mp p⟩
  intro A a
  rcases (reg.1 F f).2 A a with y|n
  · exact .inl ((exactAt A a).mpr y)
  exact .inr (fun y => n ((exactAt A a).mp y))

#print axioms branch_fiber_verify
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
