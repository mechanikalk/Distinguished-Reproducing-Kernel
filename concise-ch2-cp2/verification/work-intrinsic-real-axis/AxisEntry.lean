import AxisSelection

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
variable {B : X → X → X} {k s d : X}

namespace RealAxis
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

theorem at_frame (F : X → X → X) (l : LocalReturn F e f o) :
    RealAxis.Test F e f o ↔ ∃ t, Copies F e o t ∧ ExtensionTest.Extends F e o t :=
  (RealAxis.criterion F).trans ⟨fun h => h.2,fun h => ⟨l,h⟩⟩

/- The same question is reproduced after every return. Recording the
   equivalence is unconditional at a frame. Recording the test itself
   there is equivalent to the next table being closed. -/
theorem repeats (F : X → X → X) (l : LocalReturn F e f o) (n : Nat) :
    let s := ReflectionTest.start F l
    let t := tower s n
    let T := Entries t.2.val.1
    let C := RealAxis.Test F e f o
    let D := RealAxis.Test t.2.val.1 t.2.val.2.1 t.2.val.2.2.1 t.2.val.2.2.2
    (D ↔ C) ∧ VerifiedBit T (D ↔ C) ∧
      (VerifiedBit T C ↔ Flow.ClosedTable (Entries (tower s (n+1)).2.val.1)) := by
  intro s t T C D
  have r := (ReflectionTest.local_iff _).mp t.2.property
  have w := ExtensionTest.repeats F l n
  have a := at_frame F l
  have h := (at_frame _ t.2.property).trans (w.1.trans a.symm)
  exact ⟨h,(r.source.verified _).mpr h,(r.source.verified _).trans
    (a.trans ((r.source.verified _).symm.trans w.2.2))⟩

theorem recorded_existence :
    let a := (∃ (X : Type) (F : X → X → X) (e f o : X), RealAxis.Test F e f o) ↔
      ∃ (Y : Type) (G : Y → Y → Y), Flow.ClosedTable (Entries G) ∧ WholeComparison (Entries G)
    VerifiedBit Concise.FieldModel.constructedTable a ∧
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T a :=
  ⟨Concise.FieldModel.verify_proof _ RealAxis.existence, record_in_solutions _ RealAxis.existence⟩

#print axioms at_frame
#print axioms repeats
#print axioms recorded_existence
end RealAxis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
