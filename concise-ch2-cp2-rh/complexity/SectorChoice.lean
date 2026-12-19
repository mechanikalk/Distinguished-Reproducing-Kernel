import SectorGraphLaw

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X I J : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c m n : X}

variable {V : (I → X) → X → Prop}

/-- An observable is constant on witness rows with the same reading. -/
theorem sector_fibre (read : ∀ x, SectorHit L x ∨ ¬ SectorHit L x)
    (test : SectorTest Q e o L n V) (x : I → X) (a b : X)
    (same : SectorHit L a ↔ SectorHit L b) : V x a ↔ V x b := by
  refine test (fun _ U => U x a ↔ U x b) (fun _ _ _ leaf => sector_flat leaf x a b) ?_
  rintro _ _ p A B U _ (rfl|⟨i,rfl⟩) left right yes no
  · rcases read a with hit|miss
    · exact (yes x a hit).trans (left.trans (yes x b (same.mp hit)).symm)
    exact (no x a miss).trans (right.trans (no x b (fun h => miss (same.mpr h))).symm)
  rcases read (x i) with hit|miss
  · exact (yes x a hit).trans (left.trans (yes x b hit).symm)
  exact (no x a miss).trans (right.trans (no x b miss).symm)

/-- A selection diagram has no witness port. It returns the unit on a
    positive output and the origin on a negative one. Only yes inputs
    require a valid output, and every input receives an output. -/
def SectorSelect (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop)
    (n : X) (V : (I → X) → X → Prop) :=
  ∃ A, SectorFind Q e o L n A ∧ ∀ x, ∃ y,
    ((A x ∧ y = e) ∨ (¬ A x ∧ y = o)) ∧ ((∃ z, V x z) → V x y)

/-- One-bit selection for arbitrary verifiable relations. No promise
    of a witness, uniqueness, or existence of a choice function. -/
theorem sector_choice (read : ∀ x, SectorHit L x ∨ ¬ SectorHit L x)
    (live : SectorHit L e) (blank : ¬ SectorHit L o)
    (test : SectorTest Q e o L n V) : SectorSelect Q e o L n V := by
  refine ⟨fun x => V x e,sector_slice read test e,?_⟩
  intro x
  rcases sector_decide read test x e with yes|no
  · exact ⟨e,.inl ⟨yes,rfl⟩,fun _ => yes⟩
  refine ⟨o,.inr ⟨no,rfl⟩,?_⟩
  rintro ⟨z,valid⟩
  rcases read z with hit|miss
  · exact (no ((sector_fibre read test x z e ⟨fun _ => live,fun _ => hit⟩).mp valid)).elim
  exact (sector_fibre read test x z o
    ⟨fun h => (miss h).elim,fun h => (blank h).elim⟩).mp valid

/-- Conversely, the two fixed-answer slices suffice to build a verifier
    when validity respects the two readings. -/
theorem sector_two_slices
    (live : SectorHit L e) (blank : ¬ SectorHit L o)
    (step : IntrinsicSum Q n e m)
    (fibre : ∀ x a b, (SectorHit L a ↔ SectorHit L b) → (V x a ↔ V x b))
    (left : SectorFind Q e o L n (fun x => V x e))
    (right : SectorFind Q e o L n (fun x => V x o)) : SectorTest Q e o L m V := by
  have lift : ∀ A : (I → X) → Prop, SectorFind Q e o L n A →
      SectorTest Q e o L n (fun x _ => A x) := by
    intro A tree
    refine tree (fun k U => SectorTest Q e o L k U)
      (fun _ _ count leaf => sector_leaf count leaf) ?_
    exact fun _ _ _ _ _ _ s port l r yes no => sector_node s (.inr port) l r yes no
  refine sector_node (p:=fun _ y => y) step (.inl rfl) (lift _ left) (lift _ right) ?_ ?_
  · exact fun x y h => fibre x y e ⟨fun _ => live,fun _ => h⟩
  exact fun x y h => fibre x y o ⟨fun t => (h t).elim,fun t => (blank t).elim⟩

#print axioms sector_fibre
#print axioms SectorSelect
#print axioms sector_choice
#print axioms sector_two_slices
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
