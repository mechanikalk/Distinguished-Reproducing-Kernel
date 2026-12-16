import TempModel
import HistoryReturn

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
open SymReturn ActionFrame
open Driven EdgeTest Common
open Temperature Release

theorem Euclid.history :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    WholeComparison K ∧ History.Continues K pe pf po ∧
      ∀ x, (¬ Vanishes K pe pf x) ↔ Origin (Links K) x := by
  intro K
  have law := Euclid.thermal.1
  exact ⟨comparison_one.mpr ⟨_,_,_,law⟩,History.persistence law,fun _ => apex law Euclid.mark_bound⟩

theorem ground_history :
    let K := Entries (compactPoint (F:=Ground))
    WholeComparison K ∧ History.Continues K pe pf po ∧
      ¬ matched (ReflectionExamples.modelStage Ground) := by
  intro K
  have law := real_threshold.1
  exact ⟨comparison_one.mpr ⟨_,_,_,law⟩,History.persistence law,ReflectionExamples.no_ground⟩

theorem checked_history :
    let result := ∀ {X : Type} {K : X → X → X → Prop},
      WholeComparison K → ∃ e f o, ReturnsAt K e f o ∧ History.Continues K e f o
    VerifiedBit constructedTable result ∧
      VerifiedBit (Entries (compactPoint (F:=Euclid.Complex))) result := by
  intro result
  have h : result := fun whole => History.joint whole
  exact ⟨verify_proof _ h,record_temperature _ h⟩

#print axioms Euclid.history
#print axioms ground_history
#print axioms checked_history
end Concise.FieldModel
