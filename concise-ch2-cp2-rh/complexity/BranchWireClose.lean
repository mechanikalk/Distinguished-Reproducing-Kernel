import BranchWireExact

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

/-- Including every name of an indexed table does not change
    the indexing up to agreement. -/
theorem branch_wire_close (Q : X → X → Prop) (e o : X) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
    ∀ k S, indexed k S → indexed k (represented S) := by
  intro equal indexed represented
  intro k S cat
  obtain ⟨I,total,onto,faith⟩ := cat
  refine ⟨fun i U => ∃ V, I i V ∧ equal U V,?_,?_,?_⟩
  · intro i hi small
    obtain ⟨V,v⟩ := total i hi small
    exact ⟨V,V,v,fun _ _ => Iff.rfl⟩
  · intro U
    constructor
    · rintro ⟨V,v,eq⟩
      obtain ⟨i,a⟩ := (onto V).mp v
      exact ⟨i,V,a,eq⟩
    rintro ⟨i,V,a,eq⟩
    exact ⟨V,(onto V).mpr ⟨i,a⟩,eq⟩
  rintro i U ⟨A,a,u⟩
  obtain ⟨hi,small,cmp⟩ := faith i A a
  refine ⟨hi,small,?_⟩
  rintro j V ⟨B,b,v⟩
  exact (cmp j B b).trans
    ⟨fun eq x y => (u x y).trans ((eq x y).trans (v x y).symm),
      fun eq x y => (u x y).symm.trans ((eq x y).trans (v x y))⟩

#print axioms branch_wire_close
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
