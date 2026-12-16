import EscapeEntry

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

/- A contact tags its axial neighbour. The isolated row names itself. -/
def Tag (Q : X → X → Prop) (y z : X) :=
  Q y z ∨ (Origin Q y ∧ Origin Q z)

theorem reverse (d : DualTests Q e f o) (t : Tag Q y z) : Tag Q z y :=
  t.elim (fun g => .inl (d.1.geometry.spine.symmetric g))
    (fun g => .inr ⟨g.2,g.1⟩)

theorem unique (d : DualTests Q e f o) (ry : Radial Q e y)
    (rx : Radial Q e x) (rz : Radial Q e z)
    (a : Tag Q y x) (b : Tag Q y z) : x=z := by
  have p := d.1.geometry.spine
  rcases a with ax|⟨ay,ax⟩ <;> rcases b with bz|⟨by',bz⟩
  · exact Escape.row_injective d ry rz rx bz ax
  · exact False.elim (by' _ ax)
  · exact False.elim (ay _ bz)
  exact p.frame.axis rz (fun t => ⟨fun h => (ax t h).elim,fun h => (bz t h).elim⟩)

theorem total (d : DualTests Q e f o) (rx : Radial Q e x) :
    ∃ y, Radial Q e y ∧ Tag Q x y := by
  have p := d.1.geometry.spine
  have h : ShiftFrame Q e f := ⟨p.frame,p.moves.shifts⟩
  rcases h.zero_or rx with z|n
  · exact ⟨x,rx,.inr ⟨z,z⟩⟩
  have m := twin_mobile (flag_tests d) (flag_twin d)
  have l := flag_lift p
  obtain ⟨a,rfl⟩ := l.onto x
  have axis := l.radial_iff (k:=east p) (.inl rfl)
  obtain ⟨b,rb,ab⟩ := m.panel.moves.radial_hit m.panel.reflection m.panel.projection
    ((axis a).mpr rx) (fun ho => n ((l.origin a).mp ho))
  exact ⟨_,(axis b).mp rb,.inl ab⟩

#print axioms Tag
#print axioms total
#print axioms reverse
#print axioms unique
end Marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
