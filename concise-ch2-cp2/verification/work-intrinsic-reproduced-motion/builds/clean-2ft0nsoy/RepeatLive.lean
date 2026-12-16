import RepeatRows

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

namespace Repeat
open Common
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



/- Each printed expression determines a unique point. The reader for
   singleton predicates gives one emitter for the entire script. -/
theorem live (r : ReturnsAt K e f o) (d : Describe X) (t : TwinRepresentative (Links K) e f)
    (s : Driven.Script (Links K) e U) : Basis.Live (Links K) e U := by
  obtain ⟨choose,read⟩ := d
  obtain ⟨⟨i,j,star,edge,pr⟩,_⟩ := s
  have tests := r.source.diagonal.tests
  have m := twin_mobile tests t
  have gi := (MotionTest.generator_edge tests (x:=i)).mpr ⟨j,star,edge⟩
  have turn := (generator_iff m).mp gi
  have h := tests.1.geometry
  have b : Basis.Basic (Links K) e f i :=
    ⟨turn.panel,turn.panel.no_return (Polar.clean h.spine h.anchor),turn.turn⟩
  obtain ⟨C,ind⟩ := Basis.stream_of_trace b pr
  let P := fun n => PointEncoded (Links K) e f i (C n)
  have one (n : Nat) : ∃ x, P n x ∧ ∀ y, P n y → y=x := by
    obtain ⟨x,hx⟩ := Basis.draw b (C n)
    exact ⟨x,Basis.complete b hx,fun _ hy => Basis.view_single b (Basis.sound b hy) hx⟩
  let V := fun n => choose ⟨P n,one n⟩
  exact Basis.printed_live b ind (V:=V) (fun n => read ⟨P n,one n⟩)

#print axioms live

end Repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
