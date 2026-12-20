import BranchMatchGraph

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

/-- Against row agreement the first origin reading says
    that no member was marked. The second says that there are
    marks on distinct members. These laws need no chosen mark. -/
theorem branch_match_signal (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let sparse := fun d R (F : (X → X → Prop) → Prop) =>
      ∀ A B, level d R A → level d R B → F A → F B → equal A B
    let raw := fun d R (F : (X → X → Prop) → Prop) i j => ∃ A, level d R A ∧ F A ∧ A i j
    ∀ d R F,
      (ReadThrough Q (raw d R F) (SameRow Q) e o ↔ ¬ finds d R F) ∧
      (ReadThrough Q (ReadThrough Q (raw d R F) (SameRow Q)) (SameRow Q) e o ↔ ¬ sparse d R F) := by
  intro equal move stage level finds sparse raw
  intro d R F
  obtain ⟨_,_,zero,many⟩ := branch_match_graph w (raw d R F) e
  have hit (A : X → X → Prop) (a : level d R A) : ∃ j, A e j :=
    (branch_identify w ee (branch_last Q e o d R A a)).1
  refine ⟨zero.trans ?_,many.trans ?_⟩
  · constructor
    · rintro no ⟨A,a,p⟩
      obtain ⟨j,q⟩ := hit A a
      exact no j ⟨A,a,p,q⟩
    rintro no j ⟨A,a,p,_⟩
    exact no ⟨A,a,p⟩
  constructor
  · intro no one
    have force (A : X → X → Prop) (a : level d R A) (p : F A) : False := by
      obtain ⟨z,row⟩ := views_row (views_reverse (branch_last Q e o d R A a)) e
      refine no ⟨z,?_⟩
      intro k
      refine ⟨?_,fun y => ⟨A,a,p,(row k).mpr y⟩⟩
      rintro ⟨B,b,q,x⟩
      exact (row k).mp ((one A B a b p q e k).mpr x)
    refine no ⟨o,?_⟩
    intro k
    refine ⟨?_,fun h => (ra_origin w k h).elim⟩
    rintro ⟨A,a,p,_⟩
    exact (force A a p).elim
  rintro diff ⟨z,row⟩
  apply diff
  intro A B a b p q
  obtain ⟨j,x⟩ := hit A a
  exact branch_included_rows w ee A B (branch_last Q e o d R A a) (branch_last Q e o d R B b)
    e j x z (fun k y => (row k).mp ⟨A,a,p,y⟩) (fun k y => (row k).mp ⟨B,b,q,y⟩)

#print axioms branch_match_signal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
