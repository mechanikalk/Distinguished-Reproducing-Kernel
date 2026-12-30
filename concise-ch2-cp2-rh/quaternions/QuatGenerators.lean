import QuatSphere
import QuatInverse
import QuatDiagonal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {A B C D₁ E F G H I J K L N R S T U V W Y Z : X}

/-- In pair coordinates the three generators are (i,0), (0,1) and (0,i).
    The reversed product is distinguished even up to row agreement. -/
def QuatUnits (Q : X → X → Prop) (e o i k j : X) : Prop :=
  IntrinsicSum Q e k o ∧ am_star Q e o i j ∧ IntrinsicSum Q i j o ∧
  (¬ SameRow Q i j) ∧
  QuatMul Q e o i o i o k o ∧ QuatMul Q e o o e o e k o ∧
  QuatMul Q e o o i o i k o ∧
  QuatMul Q e o i o o e o i ∧ QuatMul Q e o o e i o o j ∧
  QuatMul Q e o o e o i i o ∧ QuatMul Q e o o i i o o e

theorem quat_units (w : rw_marked Q e o f M D P) (hi : Turn Q e o i) :
    ∃ k j, QuatUnits Q e o i k j := by
  have ri := turn_axis w hi
  obtain ⟨j,_,ij,_⟩ := am_star_total w ri
  obtain ⟨opp,inv⟩ := turn_star w hi ij
  obtain ⟨k,ek,ii⟩ := hi
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have ne : ¬ SameRow Q i j := by
    intro eq
    have io := ri_half_unique w ((ag_rows w am_refl (am_rev eq) am_refl).mp opp) (zero o).1 am_refl
    exact am_one_live w ((am_zero w inv).mpr (.inl io))
  have io := am_zero_right w ri
  exact ⟨k,j,ek,ij,opp,ne,
    ⟨j,o,k,o,o,o,ij,am_star_zero,ii,am_zero_left,io,am_zero_left,(zero k).2,(zero o).1⟩,
    ⟨o,e,o,e,o,o,am_star_zero,am_star_one,am_zero_left,am_one_left,am_zero_left,am_one_left,
      an_swap w ek,(zero o).1⟩,
    ⟨o,j,o,e,o,o,am_star_zero,ij,am_zero_left,inv,am_zero_left,io,an_swap w ek,(zero o).1⟩,
    ⟨o,e,o,o,i,o,am_star_zero,am_star_one,io,am_zero_left,am_one_right w ri,am_zero_left,
      (zero o).1,(zero i).2⟩,
    ⟨j,o,o,o,o,j,ij,am_star_zero,am_zero_left,am_one_left,am_zero_left,am_one_left,
      (zero o).1,(zero j).1⟩,
    ⟨o,j,o,j,o,o,am_star_zero,ij,am_zero_left,am_one_left,am_zero_left,am_one_left,opp,(zero o).1⟩,
    ⟨j,o,o,o,o,e,ij,am_star_zero,am_zero_left,io,am_zero_left,inv,(zero o).1,(zero e).1⟩⟩

#print axioms QuatUnits
#print axioms quat_units
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
