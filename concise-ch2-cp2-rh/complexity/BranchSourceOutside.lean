import BranchSourceCertain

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

/-- Blank and live sources outside the level give
    exactly the same marks. An entry that is blank on the first
    and well defined on marks cannot light up on the others. -/
theorem branch_source_outside (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let contact := fun (U V : X → X → Prop) => ∃ i j, U i j ∧ V i j
    let appears := fun d R (F : (X → X → Prop) → Prop) T =>
      named T ∧ ∀ A, level d R A → (F A ↔ contact A T)
    let observes := fun d R (J : (X → X → Prop) → X → X → Prop) i j
        (B : ((X → X → Prop) → Prop) → Prop) =>
      ∀ F T, appears d R F T → (J T i j ↔ B F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R →
        ∀ J i j B, (∀ U, blank U → blank (J U)) → observes d R J i j B →
         ∀ T, named T → J T i j → level d R T := by
  intro move stage level blank named contact appears observes
  intro t n d two power R r J i j B empty obs T u hit
  let off := fun _ : X → X → Prop => ¬ Q e e
  let Z := fun _ _ : X => ¬ Q e e
  have no : blank Z := fun _ _ p => p ee
  have first : appears d R off Z :=
    ⟨.inr no,fun _ _ => ⟨fun h => (h ee).elim,by rintro ⟨_,_,_,p⟩; exact p⟩⟩
  refine ((branch_source_certain w ee t n d two power R r).1 T u).resolve_right ?_
  intro away
  have second : appears d R off T := by
    refine ⟨u,?_⟩
    intro A a
    exact ⟨fun h => (h ee).elim,fun p => (away (branch_change Q e o d R A T a
      (((branch_source_record w ee d R T u).2 A a).mp p))).elim⟩
  exact empty Z no i j ((obs off Z first).mpr ((obs off T second).mp hit))

#print axioms branch_source_outside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
