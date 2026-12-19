import BranchFiberBook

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

/-- Ask for the record itself or allow the unit as a second answer.
    The same record supports both verifiers on every representative. -/
theorem branch_fiber_examples (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let verifies := fun d R m S (V : (((X → X → Prop) → Prop) → ((X → X → Prop) → Prop))) (Y : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∃ check : (X → X → Prop) → (X → X → Prop) → Prop,
        ∀ F, binary d R F → ∀ T, equal (Y F) T → binary m S (check T) ∧
          ∀ A B, level m S A → equal A B → (check T A ↔ V F B)
    let fits := fun d R b (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, binary d R F → level b Q (W F)
    let pinned := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal (Y F) A
    let withUnit := fun (Y : (((X → X → Prop) → Prop) → X → X → Prop)) F A => equal Q A ∨ equal (Y F) A
    ∀ d R b, level b Q Q → ∀ Y, fits d R b Y →
      verifies d R b Q (pinned Y) Y ∧ verifies d R b Q (withUnit Y) Y := by
  intro equal move stage level stable binary verifies fits pinned withUnit
  intro d R b unit Y fit
  have atT (F : (X → X → Prop) → Prop) (f : binary d R F) (T : X → X → Prop)
      (eq : equal (Y F) T) : binary b Q (fun A => equal T A) :=
    branch_table_test w ee b Q T (branch_change Q e o _ _ _ _ (fit F f) eq)
  have same (F : (X → X → Prop) → Prop) (T A B : X → X → Prop)
      (eq : equal (Y F) T) (ab : equal A B) : equal T A ↔ equal (Y F) B :=
    ⟨fun p i j => (eq i j).trans ((p i j).trans (ab i j)),
      fun p i j => (eq i j).symm.trans ((p i j).trans (ab i j).symm)⟩
  refine ⟨⟨fun T A => equal T A,fun F f T eq =>
    ⟨atT F f T eq,fun A B _ ab => same F T A B eq ab⟩⟩,?_⟩
  have bit := branch_table_test w ee b Q Q unit
  refine ⟨fun T A => equal Q A ∨ equal T A,?_⟩
  intro F f T eq
  have test := atT F f T eq
  have pair (A B C D : Prop) (p : A ↔ C) (q : B ↔ D) : (A ∨ B ↔ C ∨ D) := by
    constructor
    · rintro (a|b)
      · exact .inl (p.mp a)
      exact .inr (q.mp b)
    rintro (c|d)
    · exact .inl (p.mpr c)
    exact .inr (q.mpr d)
  refine ⟨⟨fun A B ab => pair _ _ _ _ (bit.1 A B ab) (test.1 A B ab),?_⟩,
    fun A B _ ab => pair _ _ _ _ (bit.1 A B ab) (same F T A B eq ab)⟩
  intro A a
  rcases bit.2 A a with x|nx
  · exact .inl (.inl x)
  rcases test.2 A a with y|ny
  · exact .inl (.inr y)
  refine .inr ?_
  rintro (p|q)
  · exact nx p
  exact ny q

#print axioms branch_fiber_examples
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
