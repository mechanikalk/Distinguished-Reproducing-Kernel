import EdgeEntry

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

namespace Common
open EdgeTest
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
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

variable {F : X → X → X}


/- Fixing a phase carries each persistent unit image to another
   persistent image for the very same script. No uniqueness is needed. -/
theorem fixed_endpoint (r : ReturnsAt K e f o) (s : Driven.Script (Links K) e U)
    (g : Corresponds D K K) (gi : Generator (Links K) e i) (di : D i i)
    (l : Left K e U o e x) (d : D x y) : Left K e U o e y := by
  have p := r.spine
  have t := r.source.diagonal.tests
  obtain ⟨b,de⟩ := (graph_iff r).mp g
  obtain ⟨M,N,pass,mx⟩ := l o (.zero p.origin)
  have partner : Partner K e x := ⟨M,N,pass.1,mx⟩
  have rx := (p.aligned_axis x).mp partner.aligned
  have nx := (survives_unit r l).1
  have hit := (RankTest.unit_at r rx nx).mp l
  obtain ⟨j,k,star,edge,pr⟩ := s.1
  have dj := bridge_generators t b de gi di ((generator_edge t).mpr ⟨k,star,edge⟩)
  have hy := bridge_intersects p b de dj star.1 pr d hit
  exact (RankTest.unit_at r (push_radial p b de d rx) (fun z => nx ((b.origin d).mpr z))).mpr hy

#print axioms fixed_endpoint

end Common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

