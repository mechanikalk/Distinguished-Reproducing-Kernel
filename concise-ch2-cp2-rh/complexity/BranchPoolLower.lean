import BranchPoolUnion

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

/-- The common output is the pool on the preceding
    level. Its marks are the existential return over the two
    roots. No prior restriction on marks is required. -/
theorem branch_pool_lower (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let square := fun A => ReadThrough Q A A
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    let mergedTables := fun (F : (X → X → Prop) → Prop) i j => ∃ U, F U ∧ U i j
    let respectsPools := fun H : (X → X → Prop) → X → X → Prop =>
      (∀ U, SameViews Q U → equal (H U) (square U)) ∧
      ∀ F, (∀ U, F U → SameViews Q U) → ∀ T, equal T (mergedTables F) →
        ∀ i j, H T i j ↔ ∃ U, F U ∧ H U i j
    let lowerMarks := fun (F : (X → X → Prop) → Prop) A => ∃ U, root A U ∧ F U
    ∀ H, respectsPools H → ∀ d m, rc_count Q e o d → IntrinsicSum Q d d m →
      ∀ R F T, equal T (raw m R F) → equal (H T) (raw d R (lowerMarks F)) := by
  intro equal move stage level root square raw mergedTables respectsPools lowerMarks
  intro H rule d m hd step R F T eq i j
  let selected := fun U => level m R U ∧ F U
  have each (U : X → X → Prop) (p : selected U) := branch_last Q e o m R U p.1
  have union : equal T (mergedTables selected) := by
    intro x y
    refine (eq x y).trans ?_
    constructor
    · rintro ⟨U,u,p,q⟩
      exact ⟨U,⟨u,p⟩,q⟩
    rintro ⟨U,⟨u,p⟩,q⟩
    exact ⟨U,u,p,q⟩
  refine (rule.2 selected each T union i j).trans ?_
  constructor
  · rintro ⟨U,u,p⟩
    have parent := (branch_project w d m hd step R U).mp u.1
    exact ⟨_,parent.2,⟨U,⟨parent.1,fun _ _ => Iff.rfl⟩,u.2⟩,(rule.1 U parent.1 i j).mp p⟩
  rintro ⟨A,a,⟨U,u,p⟩,hit⟩
  have child := (branch_root_level w d m hd step R U A u).mpr a
  exact ⟨U,⟨child,p⟩,(rule.1 U u.1 i j).mpr ((u.2 i j).mpr hit)⟩

#print axioms branch_pool_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
