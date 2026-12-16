import AxisBalls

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

namespace RealAxis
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

/- Projecting onto the unit ray gives a meeting point for any
   admissible paired readout. No copying condition enters this direction. -/
theorem extend_units (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (a : UnitStreams (Links (Entries F)) e) : ExtensionTest.Extends F e o t := by
  have d := r.source.diagonal.tests
  have h := d.1.geometry
  have ab : Abelian (Links (Entries F)) e f := dilation_order h.spine h.anchor d.2
  have g : RowGraph (Links (Entries F)) e f o (RowQuadrance (Links (Entries F)) e f o) :=
    .inl fun _ _ _ => Iff.rfl
  have recur := unit_recurrent h ab g a
  apply (ExtensionTest.extends_iff F r).mpr
  intro U u
  obtain ⟨i,gi,pr,fast,live⟩ :=
    (axis_run d).mp ((MotionTest.trace_iff d).mp ((readout_iff F r).mp u))
  obtain ⟨x,observed⟩ := actual h ab g recur gi pr fast
  exact ⟨x,(paired_intersects d g gi pr fast live).mp observed⟩

/- Copying supplies coverage and separation. The extension clause
   supplies the remaining existence part of Meets. -/
theorem unit_iff_extends (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (h : Copies F e o t) : UnitStreams (Links (Entries F)) e ↔ ExtensionTest.Extends F e o t := by
  refine ⟨extend_units F r,?_⟩
  intro ext
  have d := r.source.diagonal.tests
  have cov := OrbitTest.row_cover F r (pair_rows_all r h)
  have meet : Fibres.Meets (Links (Entries F)) e f := by
    refine ⟨?_,(meets_cover d).mpr cov,(germ_iff r).mp (pair_germ r h)⟩
    intro U run
    exact (ExtensionTest.extends_iff F r).mp ext U ((readout_iff F r).mpr
      ((MotionTest.trace_iff d).mpr ((axis_run d).mpr run)))
  exact ((recover_streams F r).mp meet).1

#print axioms extend_units
#print axioms unit_iff_extends
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
