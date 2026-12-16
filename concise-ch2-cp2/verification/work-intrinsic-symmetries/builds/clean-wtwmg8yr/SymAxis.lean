import RankEntry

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

namespace SymmetryTest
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


/- Isolate just the second half of the unit law. No existence of
   a surviving assignment for arbitrary readouts is required here. -/
def AxisTest (F : X → X → X) (e o : X) :=
  let K := Entries F
  ∀ x y, Radial (Links K) e x → Radial (Links K) e y → F x y = o →
    ∃ U a, RankTest.Readout F e o U ∧ (a=x ∨ a=y) ∧ ∀ b, Left K e U o e b ↔ b=a

theorem axis_roots (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : AxisTest F e o) : CentreRoots (Entries F) ∧ GermInvariant (Entries F) e o := by
  obtain ⟨_,v,_,rv,_,ve⟩ := r.source.diagonal.tests.1.geometry.anchor
  obtain ⟨_,a,t,_,one⟩ := s v e rv (.inl rfl) ((zero_cell F r v e).mpr ve)
  have run := (readout_iff F r).mp t
  exact ⟨roots_trace r run,pinned_germ r run ((one a).mpr rfl) (fun b => (one b).mp)⟩

#print axioms AxisTest
#print axioms axis_roots
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
