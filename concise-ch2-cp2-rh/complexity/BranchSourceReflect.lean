import BranchSourceExact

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

/-- On the actual level plus the blank table,
    two sources give identical marks exactly when their entries
    agree. -/
theorem branch_source_reflect (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let sameOn := fun d R (F G : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → (F U ↔ G U)
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let contactRecords := fun d R T => level d R T ∨ equal (fun _ _ => ¬ Q e e) T
    ∀ d R, (∀ U, contactRecords d R U → named U) ∧
      ∀ U V, contactRecords d R U → contactRecords d R V →
        (sameOn d R (fun A => contact A U) (fun A => contact A V) ↔ equal U V) := by
  intro equal move stage level sameOn blank named contact contactRecords
  intro d R
  have allowed (T : X → X → Prop) (u : contactRecords d R T) : named T := by
    rcases u with live|no
    · exact .inl (branch_last Q e o d R T live)
    exact .inr (fun i j h => (no i j).mpr h ee)
  refine ⟨allowed,?_⟩
  intro U V u v
  have left := (branch_source_record w ee d R U (allowed U u)).2
  have right := (branch_source_record w ee d R V (allowed V v)).2
  constructor
  · intro agree
    rcases u with a|no
    · exact (right U a).mp ((agree U a).mp ((left U a).mpr (fun _ _ => Iff.rfl)))
    rcases v with b|none
    · have vu := (left V b).mp ((agree V b).mpr ((right V b).mpr (fun _ _ => Iff.rfl)))
      exact fun i j => (vu i j).symm
    exact fun i j => (no i j).symm.trans (none i j)
  intro eq A a
  refine (left A a).trans (Iff.trans ?_ (right A a).symm)
  exact ⟨fun p i j => (p i j).trans (eq i j),fun p i j => (p i j).trans (eq i j).symm⟩

#print axioms branch_source_reflect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
