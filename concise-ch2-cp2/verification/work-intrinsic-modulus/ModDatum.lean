import ModNative

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open PencilMoves (product_axis zero_axis)
open Concise.FieldModel.PhaseGrowth (SymmetricReturn)
open Probes (Entries)
variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {B : X → X → X} {e f o x y z a b c d r s t u v m w k i j : X}

/-- Closure follows from the original orbit and response tests on
    one common set of marks. -/
theorem joint (B : X → X → X) :
    let K := Entries B
    let P := Links K
    (∃ e f o i, OrbitSource K e f o ∧ HasReturn P K e f o ∧
      TwinRepresentative P e f ∧ Restore (meaning P e f i) 1) ↔
    WholeComparison K ∧ Flow.ClosedTable K ∧ SymmetricReturn B ∧
      ∃ x y, B x y ≠ B y x := by
  intro K P
  apply (Probes.function_criterion B).symm.trans
  exact ⟨fun ⟨d,w⟩ => ⟨w,d,original B d w⟩,fun ⟨w,d,_⟩ => ⟨d,w⟩⟩

theorem realized (w : WholeComparison (Entries B))
    (g : RealizesKernel Q e f i (Entries B)) :
    SymmetricReturn B ∧ ∃ x y, B x y ≠ B y x :=
  original B (Probes.read_full w g (Probes.entries_read B)).2 w

/-- Use exactly the marks of the realization. -/
theorem realized_at (w : WholeComparison (Entries B))
    (g : RealizesKernel Q e f i (Entries B)) :
    FixedRoots (Links (Entries B)) e f ∧
    ∀ L, OrbitMeasure (Entries B) L → RatioFrames L ∧
      ∀ n, DrawNorm L n ↔ ∃ b, DrawReal L b ∧ DrawRead L DrawMultiply b b n := by
  obtain ⟨_,law,_⟩ := realization_marks w g
  have t := realized w g
  exact ⟨(symmetric_iff _ law).mp t.1,fun _ m => (readback law m).mp t⟩

theorem fold (p : Common.DatumTest (Entries B) e f o) :
    let K := Entries B
    let P := SymmetricReturn B ∧ ∃ x y, B x y ≠ B y x
    VerifiedBit K P ∧ Range.Early K P := by
  intro K P
  have law := ((Common.criterion _).mp p).1
  have proof : P := recovery B p
  have w := datum_full law.datum
  exact ⟨Release.record P proof _ _ w,Range.record_early P proof _ _ w⟩

#print axioms joint
#print axioms realized
#print axioms realized_at
#print axioms fold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell
