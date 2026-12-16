import ReturnCompareBase


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

theorem rv_le (r : ReturnsAt K e f o) (xx : Projective.pairing (Links K) e x x a)
    (yy : Projective.pairing (Links K) e y y b) :
    Range.Precedes K x y ↔ NormBelow (Links K) e f a b :=
  Range.radius_iff r xx yy

theorem rv_realize (s : Start Q e f o) (ox : NormBelow Q e f o x) :
    ∃ z, Projective.pairing Q e z z x := by
  obtain ⟨z,_,adj,m⟩ := lub_cone s ox
  exact ⟨z,line_pair s.1.spine adj.radial adj m⟩

theorem rv_nonneg (s : Start Q e f o) (xx : Projective.pairing Q e x x a) :
    NormBelow Q e f o a :=
  lub_nonneg s (diagonal_square s.1.spine s.from_contact xx)

theorem rv_fixed (s : Start Q e f o) (xx : Projective.pairing Q e x x a) :
    Adjoint Q e f a a :=
  norm_square_fixed s.1.spine (diagonal_square s.1.spine s.from_contact xx)

theorem rv_total (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (x y : X) : Range.Precedes K x y ∨ Range.Precedes K y x := by
  obtain ⟨_,_,xx,_⟩ := pair_value s.1.spine x x
  obtain ⟨_,_,yy,_⟩ := pair_value s.1.spine y y
  exact (lub_total h s (rv_fixed s xx) (rv_fixed s yy)).imp
    (rv_le r xx yy).mpr (rv_le r yy xx).mpr

#print axioms rv_le
#print axioms rv_realize
#print axioms rv_nonneg
#print axioms rv_fixed
#print axioms rv_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
