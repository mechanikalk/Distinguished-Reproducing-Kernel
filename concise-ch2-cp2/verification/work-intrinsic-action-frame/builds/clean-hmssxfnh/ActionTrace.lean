import ReturnSelection

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace ActionFrame
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

open SymReturn

/- The marked pair of the trace gives an axial edge. Reading that
   edge backwards in the star relation supplies an opposite of e
   and hence an origin in the same relation. -/
theorem trace_seed (tr : MotionTest.Trace (Links K) e U) :
    ∃ u, Origin (Links K) u ∧ ∃ i j, Radial (Links K) e i ∧ Radial (Links K) e j ∧ Links K i j := by
  obtain ⟨i,j,s,edge,_⟩ := tr.1
  obtain ⟨_,_,u,zero,_⟩ := (s.2.2 j s.2.1).mp (links_swap edge)
  exact ⟨u,zero,i,j,s.1,s.2.1,edge⟩

theorem trace_contrast (tr : MotionTest.Trace (Links K) e U) : Contrast K := by
  obtain ⟨u,zero,i,j,_,_,edge⟩ := trace_seed tr
  exact ⟨⟨i,j,edge⟩,fun all => zero u (all u u)⟩

#print axioms trace_seed
#print axioms trace_contrast
end ActionFrame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
