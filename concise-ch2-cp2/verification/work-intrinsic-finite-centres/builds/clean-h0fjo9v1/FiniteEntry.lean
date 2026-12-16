import FiniteSelection
import FiniteFailure
import DesignEntry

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
namespace Escape

variable {P : Pt Extension → Pt Extension → Prop}

open Probes (Entries)
open Flow

/- This table already has positive cubic reproduction on arbitrary
   homogeneous endpoints using only affine intermediates. The escape
   of the centres is proved directly, without invoking failed copying. -/
theorem cubic_escape :
    let G := compactPoint (F:=Extension)
    let P := Links (Entries G)
    ClaudeModel.Design.Gap ∧
      ¬ RealAxis.FiniteCentres P pe ∧ ¬ RealAxis.Stationary P pe ∧
      ∃ U, Printed P pe pe U ∧ FastGraph P pe U ∧ RealAxis.Compatible P pe U ∧
        (∀ j, Mark P pe j → ∃ z, RealAxis.Through P pe U j z) ∧
        ∀ z, ∃ N : Nat, ∀ n : Nat, N ≤ n → ¬ RealAxis.Through P pe U (realPt (num n)) z := by
  intro G P
  obtain ⟨list,bad⟩ := finite_failure model_edges
  have d := model_tests Extension
  have m := twin_mobile (move_tests d model_edges) (gap_twin d model_edges (model_twin Extension))
  exact ⟨ClaudeModel.Design.positive_gap,bad,
    fun st => bad (RealAxis.finite_of_stationary (real_spine model_edges) m st),list⟩

theorem recorded_finite :
    let a := (∃ (X : Type) (F : X → X → X) (e f o : X), RealAxis.FiniteTest F e f o) ↔
      ∃ (Y : Type) (G : Y → Y → Y), ClosedTable (Entries G) ∧ WholeComparison (Entries G)
    VerifiedBit constructedTable a ∧
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T a :=
  ⟨verify_proof _ RealAxis.finite_existence, record_in_solutions _ RealAxis.finite_existence⟩

#print axioms cubic_escape
#print axioms recorded_finite
end Escape
end Concise.FieldModel
