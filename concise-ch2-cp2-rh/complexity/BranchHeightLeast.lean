import BranchHeightAll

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

/-- A definite upward cut with a known working count has
    a unique least row. The least count itself works. -/
theorem branch_height_least (w : rw_marked Q e o f M D P) :
    let threshold := fun (H : X → Prop) i =>
      rc_count Q e o i ∧ ∀ k, rc_count Q e o k → (H k ↔ ¬ ro_less Q e o k i)
    let rangeTest := fun (H : X → Prop) d =>
      (∀ k, rc_count Q e o k → H k ∨ ¬ H k) ∧
      (∀ i j, rc_count Q e o i → rc_count Q e o j → ¬ ro_less Q e o j i → H i → H j) ∧ H d
    ∀ H d, rc_count Q e o d → rangeTest H d →
      ∃ i, threshold H i ∧ H i ∧ ¬ ro_less Q e o d i ∧ ∀ j, threshold H j → SameRow Q i j := by
  intro threshold rangeTest
  intro H d hd test
  obtain ⟨i,hi,di,cut,unique⟩ := branch_span_least w H test.1 test.2.1 d hd test.2.2
  exact ⟨i,⟨hi,cut⟩,(cut i hi).mpr (branch_bounds w i hi).2.1.2,di,
    fun j price => unique j price.1 price.2⟩

#print axioms branch_height_least
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
