import NativeTotalReverse

/-! Unmarked positive graphs read from raw comparisons. The scale and reciprocal use only the two table positions, their symmetries and the constant row. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def OrbitProduct (K : X → X → X → Prop) (x y z : X) :=
  ∃ o e, ConstantRow K o e ∧ SymmetryProduct K e o x y z

def OrbitInverse (K : X → X → X → Prop) (x y : X) :=
  ∃ o e, ConstantRow K o e ∧ SymmetryInverse K e x y

def OrbitSpread (K : X → X → X → Prop) (x y s : X) :=
  ∃ e f o, Trial K e f o ∧ Productive K e f o ∧ RoundTrip K e f o x y e s

def OrbitQuadrance (K : X → X → X → Prop) (x y q : X) :=
  ∃ o e s, ConstantRow K o e ∧ OrbitSpread K x y s ∧ Radial (Links K) e q ∧ PointShift (Links K) o s q e

def OrbitMeasure (K L : X → X → X → Prop) :=
  Agree L (OrbitSpread K) ∨ Agree L (OrbitQuadrance K)

theorem orbit_product_at (d : Datum K e f o) : Agree (OrbitProduct K) (SymmetryProduct K e o) := by
  intro x y z
  refine ⟨?_,fun h => ⟨_,_,(identified d).1,h⟩⟩
  rintro ⟨_,_,r,g⟩
  obtain ⟨rfl,rfl⟩ := (identified d).2.1 _ _ r
  exact g

theorem orbit_inverse_at (d : Datum K e f o) (x y : X) :
    OrbitInverse K x y ↔ SymmetryInverse K e x y := by
  refine ⟨?_,fun h => ⟨_,_,(identified d).1,h⟩⟩
  rintro ⟨_,_,r,g⟩
  obtain ⟨rfl,rfl⟩ := (identified d).2.1 _ _ r
  exact g

theorem orbit_spread_at (d : Datum K e f o) :
    Agree (OrbitSpread K) (Returned (Links K) e f o) := by
  have g := (links_tests d).1.geometry
  intro x y s
  constructor
  · rintro ⟨_,_,_,w,t,r⟩
    have v := w.datum t d
    obtain ⟨rfl,rfl⟩ := w.marks d
    have z := (links_tests v).1.geometry
    have eq := (joint_round z.spine w z.anchor _ _ _ _).mp r
    exact ((pencil_values (links_tests d)).1 _ _ _).mpr (((pencil_values (links_tests v)).1 _ _ _).mp eq)
  exact fun h => ⟨_,_,_,datum_trial d,datum_productive d,
    (joint_round g.spine (datum_trial d) g.anchor _ _ _ _).mpr h⟩

theorem orbit_quadrance_at (d : Datum K e f o) :
    Agree (OrbitQuadrance K) (PencilResidual (Links K) e f o) := by
  intro x y z
  constructor
  · rintro ⟨_,_,_,r,g,t⟩
    obtain ⟨rfl,rfl⟩ := (identified d).2.1 _ _ r
    exact ⟨_,(orbit_spread_at d _ _ _).mp g,t⟩
  exact fun ⟨_,h,t⟩ => ⟨_,_,_,(identified d).1,(orbit_spread_at d _ _ _).mpr h,t⟩

theorem orbit_measure_at (d : Datum K e f o) :
    OrbitMeasure K L ↔ PencilMeasure (Links K) e f o L := by
  have h := orbit_spread_at d
  have r := orbit_quadrance_at d
  exact ⟨fun v => v.imp (fun k x y z => (k x y z).trans (h x y z))
      (fun k x y z => (k x y z).trans (r x y z)),
    fun v => v.imp (fun k x y z => (k x y z).trans (h x y z).symm)
      (fun k x y z => (k x y z).trans (r x y z).symm)⟩

#print axioms OrbitProduct
#print axioms OrbitInverse
#print axioms OrbitSpread
#print axioms OrbitQuadrance
#print axioms OrbitMeasure
#print axioms orbit_product_at
#print axioms orbit_inverse_at
#print axioms orbit_spread_at
#print axioms orbit_quadrance_at
#print axioms orbit_measure_at
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
