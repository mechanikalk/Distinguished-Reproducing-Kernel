import BranchMatchFamilies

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

/-- To report the middle row of every comparison it
    suffices to get the comparison at Q right. This determines the
    probe itself up to row agreement if it respects row names. -/
theorem branch_match_probe (Q : X → X → Prop) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    ∀ B, ((∀ T i z, ReadThrough Q T B i z ↔ move T i z) ↔
      equal (ReadThrough Q Q B) (SameRow Q)) ∧
      ((∀ i j, SameRow Q i j → ∀ z, B i z ↔ B j z) →
        ((∀ T i z, ReadThrough Q T B i z ↔ move T i z) ↔ equal B (SameRow Q))) := by
  intro equal move
  intro B
  have law : (∀ T i z, ReadThrough Q T B i z ↔ move T i z) ↔
      equal (ReadThrough Q Q B) (SameRow Q) := by
    refine ⟨fun full => full Q,?_⟩
    intro test T i z
    constructor
    · rintro ⟨u,row,p⟩ k
      have same := (test u z).mp ⟨u,am_refl,p⟩
      exact (row k).trans (same k)
    intro row
    obtain ⟨u,same,p⟩ := (test z z).mpr am_refl
    exact ⟨u,fun k => (row k).trans (same k),p⟩
  refine ⟨law,?_⟩
  intro stableB
  refine law.trans ?_
  have same (i j : X) : ReadThrough Q Q B i j ↔ B i j := by
    refine ⟨?_,fun x => ⟨i,am_refl,x⟩⟩
    rintro ⟨k,eq,p⟩
    exact (stableB i k eq j).mpr p
  exact ⟨fun eq i j => (same i j).symm.trans (eq i j),fun eq i j => (same i j).trans (eq i j)⟩

#print axioms branch_match_probe
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
