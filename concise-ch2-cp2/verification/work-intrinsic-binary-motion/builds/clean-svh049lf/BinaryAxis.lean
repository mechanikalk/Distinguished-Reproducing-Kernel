import BinaryOrient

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

namespace Binary
open EdgeTest hiding Reports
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

open Common (Restrict)

theorem axis (d : DualTests Q e f o) (sc : Driven.Script Q e U)
    (hit : Intersects Q e U z) : Radial Q e z := by
  have p := d.1.geometry.spine
  have l := flag_lift p
  have m := twin_mobile (flag_tests d) (flag_twin d)
  obtain ⟨⟨_,gj,pr⟩,_,eq⟩ := Driven.script_lift d sc
  obtain ⟨w,rfl⟩ := l.onto z
  apply (l.radial_iff (k:=east p) (.inl rfl) w).mp
  have turn := (generator_iff m).mp gj
  have h := (flag_tests d).1.geometry
  have samples := Readings.printed_samples
    ⟨turn.panel,turn.panel.no_return (Polar.clean h.spine h.anchor),turn.turn⟩ pr
  obtain ⟨x,xv⟩ := samples _ m.panel.mark_unit
  obtain ⟨_,_,_,xv',vw⟩ := (eq w).mpr hit _ m.panel.mark_unit _ xv
  rcases vw with rfl|⟨_,_,_,_,sub,_⟩
  · rcases xv' with rfl|⟨_,_,_,_,sub,_⟩
    · obtain ⟨_,a,_⟩ := generator_phase h.spine h.anchor
        (dilation_order h.spine h.anchor (flag_tests d).2) gj
      exact ContactsTest.printed_radial h.spine a.radial pr xv
    exact sub.1
  exact sub.1

#print axioms axis

end Binary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
