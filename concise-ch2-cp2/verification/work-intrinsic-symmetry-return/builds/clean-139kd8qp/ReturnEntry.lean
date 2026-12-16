import ReturnSingleton
import ReturnIterate
import ReturnUpgrade

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite)
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.Continuity
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Fibres
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open Probes (Entries)
open MotionTest RankTest SymmetryTest ReflectionTest OrbitTest ExtensionTest
open SymReturn
namespace Euclid

/- The receipt is for the implication in both directions. It makes
   no claim to have produced an inhabitant of either side. -/
theorem recorded_restart :
    let result := (∃ (X : Type) (F : X → X → X) (e f o : X), Restart F e f o) ↔
      ∃ (Y : Type) (G : Y → Y → Y), Flow.ClosedTable (Entries G) ∧ WholeComparison (Entries G)
    VerifiedBit (Entries (compactPoint (F:=Complex))) result ∧
    VerifiedBit constructedTable result ∧
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T result :=
  ⟨((ReflectionExamples.model_frame Complex).1.source.verified _).mpr SymReturn.existence,
    verify_proof _ SymReturn.existence, record_in_solutions _ SymReturn.existence⟩

#print axioms recorded_restart
end Euclid
end Concise.FieldModel
