import MarkPoint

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
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- The local test may use a different witness at every mark. A row
   tags only one axial point, so all witnesses agree. -/
def Tracks (Q : X → X → Prop) (e : X) (U : X → X → Prop) (y : X) :=
  Radial Q e y ∧ ∀ j, Mark Q e j → ∀ u, U j u →
    ∃ z a v, Radial Q e z ∧ Tag Q y z ∧ Continuity.Radius Q e j a ∧
      Flow.Ball Q e u v a ∧ Flow.Ball Q e v z a

theorem by_tag (d : DualTests Q e f o) (ry : Radial Q e y) (rz : Radial Q e z)
    (t : Tag Q y z) : Tracks Q e U y ↔ Intersects Q e U z := by
  constructor
  · intro h j mj u val
    obtain ⟨x,a,v,rx,s,rad,b,c⟩ := h.2 j mj u val
    exact ⟨a,v,rad,b,unique d ry rx rz s t ▸ c⟩
  intro h
  refine ⟨ry,?_⟩
  intro j mj u val
  obtain ⟨a,v,rad,b,c⟩ := h j mj u val
  exact ⟨z,a,v,rz,t,rad,b,c⟩

theorem tracks_iff (d : DualTests Q e f o) :
    Tracks Q e U y ↔ Radial Q e y ∧ ∃ z, Radial Q e z ∧ Tag Q y z ∧ Intersects Q e U z := by
  constructor
  · intro h
    obtain ⟨z,rz,t⟩ := total d h.1
    exact ⟨h.1,z,rz,t,(by_tag d h.1 rz t).mp h⟩
  rintro ⟨ry,_,rz,t,h⟩
  exact (by_tag d ry rz t).mpr h

#print axioms Tracks
#print axioms by_tag
#print axioms tracks_iff
end Marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
