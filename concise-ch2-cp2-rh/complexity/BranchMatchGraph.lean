import BranchMatchForm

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

/-- A product against row agreement retains exactly the row
    match used in every continuation. The origin column tests silence.
    The graph and its use require no naming rule for a matching row. -/
theorem branch_match_graph (w : rw_marked Q e o f M D P) :
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    ∀ T i,
      (∀ z, ReadThrough Q T (SameRow Q) i z ↔ move T i z) ∧
      (∀ S j, ReadThrough Q T S i j ↔ ∃ z, ReadThrough Q T (SameRow Q) i z ∧ S z j) ∧
      (ReadThrough Q T (SameRow Q) i o ↔ ∀ k, ¬ T i k) ∧
      (ReadThrough Q (ReadThrough Q T (SameRow Q)) (SameRow Q) i o ↔ ¬ ∃ z, move T i z) := by
  intro move
  intro T i
  have graph (A : X → X → Prop) (z : X) : ReadThrough Q A (SameRow Q) i z ↔ move A i z := by
    refine ⟨?_,fun row => ⟨z,row,am_refl⟩⟩
    rintro ⟨u,row,same⟩ k
    exact (row k).trans (same k)
  have zero (A : X → X → Prop) : ReadThrough Q A (SameRow Q) i o ↔ ∀ k, ¬ A i k :=
    (graph A o).trans ⟨fun row k p => ra_origin w k ((row k).mp p),
      fun no k => ⟨fun p => (no k p).elim,fun p => (ra_origin w k p).elim⟩⟩
  refine ⟨graph T,?_,zero T,(zero _).trans ?_⟩
  · intro S j
    constructor
    · rintro ⟨z,row,p⟩
      exact ⟨z,(graph T z).mpr row,p⟩
    rintro ⟨z,row,p⟩
    exact ⟨z,(graph T z).mp row,p⟩
  refine ⟨?_,fun no z h => no ⟨z,(graph T z).mp h⟩⟩
  rintro no ⟨z,row⟩
  exact no z ((graph T z).mpr row)

#print axioms branch_match_graph
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
