import BranchScaleDecision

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

/-- A zero allowance forces a constant answer. At a successor allowance
    the first question has two continuations at the preceding count.
    A constant leaf can use the supplied parent on both sides. -/
theorem branch_height_top (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let direct := fun d R k W =>
      ∀ P : X → (((X → X → Prop) → Prop) → X → X → Prop) → Prop,
        (∀ i T, rc_count Q e o i → P i (fun _ => T)) →
        (∀ i j A Y Z V, rc_count Q e o i → IntrinsicSum Q i e j →
          level d R A → P i Y → P i Z →
          (∀ F, binary d R F → (F A → equal (V F) (Y F)) ∧ (¬ F A → equal (V F) (Z F))) →
          P j V) → P k W
    let top := fun d R i (W : (((X → X → Prop) → Prop) → X → X → Prop)) =>
      ∃ A Y Z, level d R A ∧ direct d R i Y ∧ direct d R i Z ∧
        ∀ F, binary d R F → (F A → equal (W F) (Y F)) ∧ (¬ F A → equal (W F) (Z F))
    ∀ d R A, level d R A → ∀ k W, direct d R k W →
      (SameRow Q k o → ∃ T, ∀ F, binary d R F → equal (W F) T) ∧
      ∀ i, rc_count Q e o i → IntrinsicSum Q i e k → top d R i W := by
  intro equal move stage level stable binary direct top d R A a k W path
  let result := fun j (V : (((X → X → Prop) → Prop) → X → X → Prop)) =>
    (SameRow Q j o → ∃ T, ∀ F, binary d R F → equal (V F) T) ∧
    ∀ i, rc_count Q e o i → IntrinsicSum Q i e j → top d R i V
  let both := fun j V => (∀ l, SameRow Q j l → direct d R l V) ∧ result j V
  suffices full : both k W from full.2
  refine path both ?_ ?_
  · intro j T hj
    refine ⟨fun l jl _ leaf _ => leaf l T (branch_count_row w hj jl),
      fun _ => ⟨T,fun _ _ _ _ => Iff.rfl⟩,?_⟩
    intro i hi _
    have stop : direct d R i (fun _ => T) := fun _ leaf _ => leaf i T hi
    exact ⟨A,fun _ => T,fun _ => T,a,stop,stop,
      fun _ _ => ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩⟩
  intro i j B Y Z V hi step b y z law
  refine ⟨?_,fun zero => (roc_live w hi step zero).elim,?_⟩
  · intro l jl P leaf ask
    exact ask i l B Y Z V hi ((ag_rows w am_refl am_refl jl).mp step) b
      (y.1 i am_refl P leaf ask) (z.1 i am_refl P leaf ask) law
  intro h _ hj
  have ih := rc_injective w step hj am_refl
  exact ⟨B,Y,Z,b,y.1 h ih,z.1 h ih,law⟩

#print axioms branch_height_top
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
