import NativeStateSymmetryTests
import NativeStateSymmetryGroup
import NativeStateSymmetryEquivalence

/-! Uniqueness holds up to simultaneous reindexing. Pointwise uniqueness is equivalent to fixing the unit supplied by a constant row. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem marked_equivalent (h : Solution Q K) (l : Solution P L) :
    (∃ D, Corresponds D K L) ↔ ∃ D, Bridge Q P D := by
  obtain ⟨_,_,_,u⟩ := h
  obtain ⟨_,_,_,v⟩ := l
  exact equivalent_tables u v

theorem same_incidence (h : Solution Q K) (l : Solution Q L) :
    ∃ D, Corresponds D K L :=
  (marked_equivalent h l).mpr ⟨_,bridge_identity Q⟩

theorem state_unique (h : Solution Q K) (l : Solution Q L) :
    Agree K L ↔ ∀ a, UnitRow K a ↔ UnitRow L a := by
  constructor
  · intro k a
    exact exists_congr fun _ => forall_congr' fun _ => k _ _ _
  intro t
  obtain ⟨_,_,_,u⟩ := h
  obtain ⟨_,_,_,v⟩ := l
  exact (u.unit v).mpr (by
    obtain ⟨_,r⟩ := (t _).mp ⟨_,(identified u.1).1⟩
    exact ((identified v.1).2.1 _ _ r).2)

theorem one_class : Admissible Q ↔
    ∃ K, Solution Q K ∧ ∀ L, Solution Q L → ∃ D, Corresponds D K L := by
  refine solution_iff.trans ⟨fun ⟨K,h⟩ => ⟨K,h,fun _ => same_incidence h⟩,
    fun ⟨K,h,_⟩ => ⟨K,h⟩⟩

theorem two_representatives (d : Admissible Q) :
    ∃ K L D, Solution Q K ∧ Solution Q L ∧ ¬ Agree K L ∧ Corresponds D K L := by
  obtain ⟨_,h⟩ := admissible_iff.mp d
  obtain ⟨_,_,_,_,_,_,_,u,v,n⟩ := two_solutions h
  obtain ⟨D,c⟩ := same_incidence ⟨_,_,_,u⟩ ⟨_,_,_,v⟩
  exact ⟨_,_,D,⟨_,_,_,u⟩,⟨_,_,_,v⟩,n,c⟩

theorem separated_unique (d : SeparatedRows Q) (h : Solution Q K) (l : Solution Q L) :
    ∃ D, Corresponds D K L ∧ RigidMap D ∧
      (∀ x y, Chain D (Reverse D) x y ↔ x=y) ∧
      (∀ x y, Chain (Reverse D) D x y ↔ x=y) := by
  obtain ⟨_,_,_,u⟩ := id h
  obtain ⟨_,_,_,v⟩ := id l
  obtain ⟨D,c⟩ := same_incidence h l
  have t := ((state_iff u v).mp c).1
  have b := rigid_bridge d d t
  exact ⟨_,c,b,(rigid_iff t).mp b⟩

theorem classify_all :
    Admissible Q ↔
      (∃ K, Solution Q K) ∧
      (∀ K L, Solution Q K → Solution Q L → ∃ D, Corresponds D K L) ∧
      (∃ K L, Solution Q K ∧ Solution Q L ∧ ¬ Agree K L) ∧
      (∀ K L, Solution Q K → Solution Q L → (Agree K L ↔ ∀ a, UnitRow K a ↔ UnitRow L a)) := by
  refine ⟨fun d => ?_,fun h => solution_iff.mpr h.1⟩
  obtain ⟨_,_,_,h,l,t,_⟩ := two_representatives d
  exact ⟨solution_iff.mp d,fun _ _ => same_incidence,⟨_,_,h,l,t⟩,fun _ _ => state_unique⟩

#print axioms marked_equivalent
#print axioms same_incidence
#print axioms state_unique
#print axioms one_class
#print axioms two_representatives
#print axioms separated_unique
#print axioms classify_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
