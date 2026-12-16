import ReflectLift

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

namespace ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


theorem change_grid {R' : X → X → Prop} (a : Equivalent Q R') (b c x : X) :
    Grid Q e f b c x ↔ Grid R' e f b c x :=
  and_congr (a.radial e b) (and_congr (a.radial e c) (and_congr (a.same e b x)
    (exists_congr fun u => exists_congr fun v => and_congr
      (and_congr (a.same e e u) (a.same f f u))
      (and_congr (a.radial u v) (and_congr (a.same e c v) (a.same f x v))))))

/- The very same turn that exchanges the inputs to each cell is the
   required pairing for the incidence read from the first flag table. -/
theorem next_twin (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    let p := r.source.diagonal.tests.1.geometry.spine
    let G := flag_function F r
    ∀ u, Twin (Links (Entries G)) (east p) (north p) u (Flag.turn p u) := by
  intro p G u
  have d := r.source.diagonal.tests
  have eq := lift_edges F r
  let m := mirrorMap p (dilation_order p d.1.geometry.anchor d.2)
  obtain ⟨a,b,h⟩ := (flag_spine p).cover u
  have k := (m.grid (east p) (north p) a b u).mp h
  exact ⟨a,b,a.turn p,b.turn p,(change_grid eq _ _ _).mp h,(change_grid eq _ _ _).mp k,
    (gap_adjoint (flag_tests d) eq _ _).mp (flag_adjoint p a h.1),
    (gap_adjoint (flag_tests d) eq _ _).mp (flag_adjoint p b h.2.1)⟩

theorem transposes (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    let p := r.source.diagonal.tests.1.geometry.spine
    let G := flag_function F r
    ∀ x y, Flag.turn p (G x y)=G y x :=
  fun _ _ => rfl

#print axioms change_grid
#print axioms next_twin
#print axioms transposes
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
