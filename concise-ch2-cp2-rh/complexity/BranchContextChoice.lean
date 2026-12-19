import BranchCheckSupport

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

/-- A change of context permutes the available terminals. Existence
    descends all the way to the unit. Given one accepted output, solving
    for its preimage gives a rule respecting names of full contexts. -/
theorem branch_context_choice (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let passes := fun d R (F : (X → X → Prop) → Prop) B =>
      ∃ U, level d R U ∧ F (ReadThrough Q B U)
    ∀ d, rc_count Q e o d → ∀ R F, stable F →
      (∀ B, level d Q B → (passes d R F B ↔ finds d R F)) ∧
      (finds d R F ↔ ∃ W : (X → X → Prop) → X → X → Prop,
        (∀ B, level d Q B → level d R (W B) ∧ F (ReadThrough Q B (W B))) ∧
        ∀ B C, level d Q B → level d Q C → equal B C → equal (W B) (W C)) := by
  intro equal move stage level stable finds passes d hd R F ok
  let edge := fun A Z Y => SameViews Q Y ∧ equal (ReadThrough Q A Y) Z
  let solve := fun A Z i j => ∃ Y, edge A Z Y ∧ Y i j
  have reach := branch_solve_depth w ee d hd R
  have back (B : X → X → Prop) (b : level d Q B) : passes d R F B → finds d R F := by
    rintro ⟨U,u,p⟩
    exact ⟨_,(branch_terminal_product w ee d Q R B U b u R).mpr
      (fun _ _ => views_through u.1 (fun _ => Iff.rfl)),p⟩
  have choose (Z : X → X → Prop) (z : level d R Z) (p : F Z)
      (B : X → X → Prop) (b : level d Q B) :
      level d R (solve B Z) ∧ F (ReadThrough Q B (solve B Z)) :=
    ⟨(reach B Z b z).1,(ok _ _ (reach B Z b z).2).mpr p⟩
  constructor
  · intro B b
    refine ⟨back B b,?_⟩
    rintro ⟨Z,z,p⟩
    exact ⟨_,choose Z z p B b⟩
  constructor
  · rintro ⟨Z,z,p⟩
    refine ⟨fun B => solve B Z,choose Z z p,?_⟩
    intro B C b _ bc
    have law := branch_solve w ee B Z (branch_last Q e o d Q B b) (branch_last Q e o d R Z z)
    exact law.2.2 C Z bc (fun _ _ => Iff.rfl)
  rintro ⟨W,sel,_⟩
  have unit := branch_unit_return w d hd
  exact back Q unit ⟨_,sel Q unit⟩

/-- Reversing the two answers preserves definiteness. -/
theorem branch_negate (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    ∀ d R F, binary d R F → binary d R (fun U => ¬ F U) := by
  intro equal move stage level stable binary d R F ok
  constructor
  · intro A B ab
    exact ⟨fun no p => no ((ok.1 A B ab).mpr p),fun no p => no ((ok.1 A B ab).mp p)⟩
  intro U u
  rcases ok.2 U u with p|no
  · exact .inr (fun neg => neg p)
  exact .inl no

#print axioms branch_context_choice
#print axioms branch_negate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
