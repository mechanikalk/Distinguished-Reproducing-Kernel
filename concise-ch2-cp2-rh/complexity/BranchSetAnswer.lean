import BranchAnswerRecovery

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

/-- Set the answer at one parent in both ways. Every name of that
    parent changes together, and every other answer is preserved. -/
theorem branch_set_answer (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    ∀ d R A, level d R A → ∀ F, binary d R F →
      ∃ H J, binary d R H ∧ binary d R J ∧ H A ∧ ¬ J A ∧
        ∀ U, level d R U → ¬ equal A U → (H U ↔ F U) ∧ (J U ↔ F U) := by
  intro equal move stage level stable binary d R A a F test
  have pin := branch_table_test w ee d R A a
  have self : equal A A := fun _ _ => Iff.rfl
  refine ⟨fun U => equal A U ∨ F U, fun U => ¬ equal A U ∧ F U,
    ⟨?_,?_⟩, ⟨?_,?_⟩, .inl self, fun p => p.1 self, ?_⟩
  · intro U V uv
    have h := pin.1 U V uv
    have g := test.1 U V uv
    constructor
    · rintro (p|p)
      · exact .inl (h.mp p)
      exact .inr (g.mp p)
    rintro (p|p)
    · exact .inl (h.mpr p)
    exact .inr (g.mpr p)
  · intro U u
    rcases pin.2 U u with p|p
    · exact .inl (.inl p)
    rcases test.2 U u with q|q
    · exact .inl (.inr q)
    exact .inr (fun h => q (h.resolve_left p))
  · intro U V uv
    have h := pin.1 U V uv
    have g := test.1 U V uv
    exact ⟨fun p => ⟨fun q => p.1 (h.mpr q), g.mp p.2⟩,
      fun p => ⟨fun q => p.1 (h.mp q), g.mpr p.2⟩⟩
  · intro U u
    rcases pin.2 U u with p|p
    · exact .inr (fun h => h.1 p)
    rcases test.2 U u with q|q
    · exact .inl ⟨p,q⟩
    exact .inr (fun h => q h.2)
  intro U _ apart
  exact ⟨⟨fun h => h.resolve_left apart, fun p => .inr p⟩,
    ⟨fun h => h.2, fun p => ⟨apart,p⟩⟩⟩

#print axioms branch_set_answer
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
