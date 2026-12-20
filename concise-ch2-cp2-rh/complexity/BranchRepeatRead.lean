import BranchRepeatCanonical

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

/-- At any prescribed base, the output is the base read through
    the common factor. A positive entry can only come from a live input. -/
theorem branch_repeat_read (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let normalized := fun m K (J : (X → X → Prop) → X → X → Prop) =>
      SameViews Q K ∧ (∀ U, blank U → blank (J U)) ∧
      ∀ U, SameViews Q U → ∃ A, level m A U ∧ equal (J U) (ReadThrough Q K A)
    ∀ m K J, normalized m K J →
      (∀ U, named U → named (J U)) ∧
      (∀ U, named U → ∀ i j, J U i j → SameViews Q U ∧ SameViews Q (J U)) ∧
      (∀ U V, named U → equal U V → equal (J U) (J V)) ∧
      ∀ S U, level m S U → equal (J U) (ReadThrough Q K S) := by
  intro equal move stage level blank named normalized
  intro m K J norm
  obtain ⟨k,empty,law⟩ := norm
  have live (U : X → X → Prop) (u : SameViews Q U) : SameViews Q (J U) := by
    obtain ⟨A,a,eq⟩ := law U u
    exact views_congr (views_product w.1 k a.1) (fun i j => (eq i j).symm)
  have read (S U : X → X → Prop) (u : level m S U) : equal (J U) (ReadThrough Q K S) := by
    obtain ⟨A,a,eq⟩ := law U (branch_last Q e o m S U u)
    have agree := (branch_leaf w ee).2 m A S U U a u (fun _ _ => Iff.rfl)
    have change := branch_product_congr (Q:=Q) (show equal K K from fun _ _ => Iff.rfl) agree
    exact fun i j => (eq i j).trans (change i j)
  refine ⟨?_,?_,?_,read⟩
  · rintro U (u|no)
    · exact .inl (live U u)
    exact .inr (empty U no)
  · intro U u i j hit
    have v := u.resolve_right (fun no => empty U no i j hit)
    exact ⟨v,live U v⟩
  rintro U V (u|no) eq
  · obtain ⟨A,a,out⟩ := law U u
    have other := read A V (branch_change Q e o m A U V a eq)
    exact fun i j => (out i j).trans (other i j).symm
  have none : blank V := fun i j h => no i j ((eq i j).mpr h)
  exact fun i j => ⟨fun h => (empty U no i j h).elim,fun h => (empty V none i j h).elim⟩

#print axioms branch_repeat_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
