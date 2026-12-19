import BranchWireReturn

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

/-- The rows of the two indices decide agreement of represented
    tables, including names outside the indexed family. -/
theorem branch_carrier_test (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    let represented := fun (S : ((X → X → Prop) → Prop)) A => ∃ U, S U ∧ equal A U
    ∀ k (T : (X → X → Prop) → Prop), indexed k T →
      ∀ A B, represented T A → represented T B → equal A B ∨ ¬ equal A B := by
  intro equal indexed represented
  rintro k T ⟨I,_,onto,faith⟩ A B ⟨U,u,au⟩ ⟨V,v,bv⟩
  obtain ⟨i,iu⟩ := (onto U).mp u
  obtain ⟨j,jv⟩ := (onto V).mp v
  obtain ⟨hi,_,pin⟩ := faith i U iu
  have hj := (faith j V jv).1
  have compare : SameRow Q i j ↔ equal A B := by
    refine (pin j V jv).trans ?_
    exact ⟨fun uv x y => (au x y).trans ((uv x y).trans (bv x y).symm),
      fun ab x y => (au x y).symm.trans ((ab x y).trans (bv x y))⟩
  rcases ro_total w (rc_self w hi) (rc_self w hj) with eq|lt|gt
  · exact .inl (compare.mp eq)
  · exact .inr (fun ab => ro_strict w lt (compare.mpr ab))
  exact .inr (fun ab => ro_strict w gt (am_rev (compare.mpr ab)))

#print axioms branch_carrier_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
