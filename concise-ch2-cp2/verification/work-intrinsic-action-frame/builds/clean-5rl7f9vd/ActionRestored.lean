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

/- The meeting supplies every original comparison. Its uniqueness
   rules out additional labels even for an arbitrary ternary table. -/
theorem restored (r : ReturnsAt K e f o) (meet : Fibres.Meets (Links K) e f)
    (tr : MotionTest.Trace (Links K) e U) : Agree K (Redo K e U) := by
  have d := r.source.diagonal.tests
  have run := (MotionTest.trace_iff d).mp tr
  obtain ⟨v,hit,unique⟩ := Fibres.exact_hit d meet ((axis_run d).mp run)
  have active := (redo_active r run).mpr ⟨v,hit⟩
  exact fun x y z => ⟨active x y z,redo_sound r
    (fun a b left right => (unique a left).trans (unique b right).symm)⟩

theorem continues (r : ReturnsAt K e f o) (meet : Fibres.Meets (Links K) e f)
    (tr : MotionTest.Trace (Links K) e U) :
    ∃ j V, MotionTest.Trace (Links (Redo K e U)) j V := by
  have eq := restored r meet tr
  have h : Equivalent (Links K) (Links (Redo K e U)) :=
    fun x y => or_congr (eq.edges x y) (eq.edges y x)
  exact ⟨e,U,trace_along h tr⟩

#print axioms restored
#print axioms continues
end ActionFrame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
