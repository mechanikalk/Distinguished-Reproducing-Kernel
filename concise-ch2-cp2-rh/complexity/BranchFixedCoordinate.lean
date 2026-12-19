import BranchAdaptiveReturn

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

/-- If one answer suffices at each input, the parent controlling
    the all-off input suffices at every input. -/
theorem branch_fixed_coordinate (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let fixedAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) A =>
      ∀ F G, binary d R F → binary d R G → (F A ↔ G A) → equal (W F) (W G)
    let localAt := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) F A =>
      ∀ G, binary d R G → (F A ↔ G A) → equal (W F) (W G)
    ∀ d R W, (∀ F, binary d R F → ∃ A, level d R A ∧ localAt d R W F A) ↔
      ∃ A, level d R A ∧ fixedAt d R W A := by
  intro equal move stage level stable binary fixedAt localAt d R W
  constructor
  · intro each
    let off := fun _ : X → X → Prop => ¬ Q e e
    have zero : binary d R off := ⟨fun _ _ _ => Iff.rfl,fun _ _ => .inr (fun h => h ee)⟩
    obtain ⟨A,a,base⟩ := each off zero
    have split (F : (X → X → Prop) → Prop) (f : binary d R F) :
        localAt d R W F A ∨ equal (W F) (W off) := by
      obtain ⟨B,b,atB⟩ := each F f
      rcases (branch_table_test w ee d R A a).2 B b with ab|apart
      · exact .inl (fun G g same => atB G g
          ((f.1 A B ab).symm.trans (same.trans (g.1 A B ab))))
      obtain ⟨_,J,_,j,_,no,keep⟩ := branch_set_answer w ee d R A a F f
      have fj := atB J j (keep B b apart).2.symm
      have oj := base J j ⟨fun h => (h ee).elim,fun h => (no h).elim⟩
      exact .inr (fun x y => (fj x y).trans (oj x y).symm)
    refine ⟨A,a,?_⟩
    intro F G f g same
    rcases split F f with first|fo
    · exact first G g same
    rcases split G g with second|go
    · exact fun x y => (second F f same.symm x y).symm
    exact fun x y => (fo x y).trans (go x y).symm
  rintro ⟨A,a,fixed⟩ F f
  exact ⟨A,a,fun G g => fixed F G f g⟩

#print axioms branch_fixed_coordinate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
