import BranchOverlapExample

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

/-- One common selection on the candidate level settles existence
    on each input. Its truth value depends only on the input answers. -/
theorem branch_fiber_boolean (Q : X → X → Prop) (e o : X) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let regular := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      (∀ F, binary d R F → binary m S (V F)) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → sameOn m S (V F) (V G)
    let rule := fun d (pick : (X → X → Prop) → ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ R F, SameViews Q R → binary d R F →
        level d R (pick R F) ∧ (F (pick R F) ↔ finds d R F) ∧
        ∀ S G, equal R S → binary d S G → sameOn d R F G → equal (pick R F) (pick S G)
    let definiteHit := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) =>
      ∀ F, binary d R F → finds m S (V F) ∨ ¬ finds m S (V F)
    let clear := fun d R (C : (((X → X → Prop) → Prop) → Prop)) =>
      (∀ F, binary d R F → C F ∨ ¬ C F) ∧
      ∀ F G, binary d R F → binary d R G → sameOn d R F G → (C F ↔ C G)
    ∀ d R m S V, regular d R m S V → ∀ pick, rule m pick → SameViews Q S →
      (∃ A, level m S A) ∧ definiteHit d R m S V ∧ clear d R (fun F => finds m S (V F)) := by
  intro equal move stage level stable binary sameOn finds regular rule definiteHit clear
  intro d R m S V reg pick select s
  have all : binary m S (fun _ => Q e e) := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inl ee⟩
  have test : definiteHit d R m S V := by
    intro F f
    obtain ⟨a,p,_⟩ := select S (V F) s (reg.1 F f)
    rcases (reg.1 F f).2 _ a with yes|no
    · exact .inl (p.mp yes)
    exact .inr (fun someHit => no (p.mpr someHit))
  refine ⟨⟨_,(select S _ s all).1⟩,test,test,?_⟩
  intro F G f g eq
  have law := reg.2 F G f g eq
  constructor
  · rintro ⟨A,a,h⟩
    exact ⟨A,a,(law A a).mp h⟩
  rintro ⟨A,a,h⟩
  exact ⟨A,a,(law A a).mpr h⟩

#print axioms branch_fiber_boolean
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
