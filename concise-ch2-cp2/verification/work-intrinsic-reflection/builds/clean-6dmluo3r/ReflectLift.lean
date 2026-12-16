import MarkEntry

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

/- Projection identifies the evaluator on flags with the original
   compact graph. The flag incidence therefore reconstructs the
   evaluator even before any tests on infinite runs. -/
theorem lift_reconstruct (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    let p := r.source.diagonal.tests.1.geometry.spine
    Reconstructs (FlagPlane (Links (Entries F)) e f) (east p) (north p) (center p)
      (Entries (Fibres.flag_function F r)) := by
  intro p
  have d := r.source.diagonal.tests
  have k := exact_graph r (Q:=Links (Entries F)) (fun _ _ => Iff.rfl)
  refine direct_dual.mpr ⟨dual_tests_start.mp (flag_tests d),?_⟩
  intro x y z
  exact (flag_entries F r x y z).symm.trans
    ((k x.point y.point z.point).trans (dual_on_flags p d.1.geometry.anchor true x y z).symm)

theorem lift_return (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    let p := r.source.diagonal.tests.1.geometry.spine
    let G := Fibres.flag_function F r
    ReturnsAt (Entries G) (east p) (north p) (center p) := by
  intro p G
  obtain ⟨eq,k,_⟩ := (lift_reconstruct F r).both
  apply datum_returns_at
  exact dual_tests_datum.mpr ⟨move_tests (flag_tests r.source.diagonal.tests) eq,
    fun x y z => (k x y z).trans (eq.dual (east p) true x y z)⟩

theorem lift_edges (F : X → X → X) (r : ReturnsAt (Entries F) e f o) :
    Equivalent (FlagPlane (Links (Entries F)) e f)
      (Links (Entries (Fibres.flag_function F r))) :=
  fun x y => ((lift_reconstruct F r).both.1 x y).trans
    (datum_links (lift_return F r).datum x y).symm

#print axioms lift_reconstruct
#print axioms lift_return
#print axioms lift_edges
end ReflectionTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
