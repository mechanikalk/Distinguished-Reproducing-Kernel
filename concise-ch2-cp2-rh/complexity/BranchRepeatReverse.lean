import BranchRepeatAxis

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

/-- A live empty output has a positive entry controlled by one
    parent. Distinguishing the empty input from every singleton
    forces every parent to agree with that one. -/
theorem branch_repeat_reverse (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let off := fun _ : X → X → Prop => ¬ Q e e
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let point := fun A => fun V => equal A V
    let basic := fun d R (C : ((X → X → Prop) → Prop) → Prop) =>
      C off ∧ ∀ A, level d R A → C (point A)
    let localCells := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ F, C F → ∀ i j, ∃ A, level d R A ∧
        ∀ G, C G → (F A ↔ G A) → (W F i j ↔ W G i j)
    let takes := fun d R (C : ((X → X → Prop) → Prop) → Prop)
        (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      localCells d R C W ∧ ∀ F, C F → named (W F)
    let seesPoints := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      ∀ A, level d R A → ¬ equal (W off) (W (point A))
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ C W, basic d R C → (∀ F, C F → binary d R F) →
        takes d R C W → seesPoints d R W → SameViews Q (W off) → ¬ ro_less Q e o e d := by
  intro equal move stage level stable binary off blank named point basic localCells takes seesPoints
  intro t n d two power R r C W base inputs allowed sees live
  obtain ⟨⟨j,hit⟩,pin⟩ := branch_identify w ee live
  obtain ⟨U,u,read⟩ := allowed.1 off base.1 e j
  have fixed (A : X → X → Prop) (a : level d R A) : equal A U := by
    have ca := base.2 A a
    refine ((inputs (point A) ca).2 U u).resolve_right ?_
    intro no
    have same : off U ↔ point A U := ⟨fun h => (h ee).elim,fun h => (no h).elim⟩
    have entry := (read (point A) ca same).mp hit
    rcases allowed.2 (point A) ca with v|empty
    · exact sees A a ((pin e j hit _ v).mp entry)
    exact empty e j entry
  have idx := branch_index_level w ee t n d two power R r
  refine (branch_sparse_index w d (level d R) (branch_power_cancel w two power).1 idx).mp ?_
  exact fun A B a b i k => (fixed A a i k).trans (fixed B b i k).symm

#print axioms branch_repeat_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
