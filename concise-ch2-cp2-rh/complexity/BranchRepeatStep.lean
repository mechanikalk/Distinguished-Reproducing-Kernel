import BranchRepeatRaw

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

/-- A two-sided return doubles the power of the varying table.
    The fixed probe changes only the common factor. -/
theorem branch_repeat_step (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let square := fun U => ReadThrough Q U U
    let tie := fun S U => ReadThrough Q U (ReadThrough Q S U)
    let normalized := fun m K (J : (X → X → Prop) → X → X → Prop) =>
      SameViews Q K ∧ (∀ U, blank U → blank (J U)) ∧
      ∀ U, SameViews Q U → ∃ A, level m A U ∧ equal (J U) (ReadThrough Q K A)
    ∀ m b, rc_count Q e o m → IntrinsicSum Q m m b →
      ∀ S, SameViews Q S → ∀ K J, normalized m K J →
        normalized b (ReadThrough Q S (square K)) (fun U => tie S (J U)) := by
  intro equal move stage level blank square tie normalized
  intro m b hm mm S s K J norm
  obtain ⟨k,empty,law⟩ := norm
  refine ⟨views_product w.1 s (views_product w.1 k k),?_,?_⟩
  · rintro U no i j ⟨_,_,x,_,hit⟩
    exact empty U no x j hit
  intro U u
  obtain ⟨A,a,eq⟩ := law U u
  have live := views_congr (views_product w.1 k a.1) (fun i j => (eq i j).symm)
  obtain ⟨moveUp,exchange⟩ := branch_repeat_product w ee m b hm mm
  have flip := branch_commute w ee live (views_product w.1 s live)
  have pair := branch_product_congr (Q:=Q) eq eq
  have twice := exchange K A K A k a.1 k a.1
  have merge := branch_product_congr (Q:=Q) (show equal S S from fun _ _ => Iff.rfl)
    (show equal (square (J U)) (ReadThrough Q (square K) (square A)) from
      fun i j => (pair i j).trans (twice i j))
  refine ⟨square A,moveUp A U a,?_⟩
  intro i j
  exact (flip i j).trans ((views_associate s live live w.1 i j).trans ((merge i j).trans
    (views_associate s (views_product w.1 k k) (views_product w.1 a.1 a.1) w.1 i j).symm))

#print axioms branch_repeat_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
