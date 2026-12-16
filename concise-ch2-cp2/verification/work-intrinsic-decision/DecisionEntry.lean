import DecisionLoop
import DecisionScope
import DecisionMarked

/- Record a theorem in every realization. A second check records the same
   proof in the independently constructed, incomplete table. -/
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
open NativeIncidencePlane (Numeral)
open PencilMoves (drawn_axis product_axis)

theorem record_in_solutions (P : Prop) (p : P) :
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T P := by
  rintro Y T whole ⟨R,a,b,c,g⟩
  obtain ⟨_,r,_⟩ := realization_marks whole g
  exact (r.source.verified P).mpr p

theorem existence_requires_decision
    (full : ∃ (X : Type) (K : X → X → X → Prop), WholeComparison K ∧
      ∃ Q e f i, RealizesKernel Q e f i K) :
    ∀ bits : Nat → Bool, (∀ n, bits n = false) ∨ ¬ (∀ n, bits n = false) := by
  obtain ⟨_,_,w,_,_,_,_,g⟩ := full
  exact realization_wlpo w g

theorem realized_readback (w : WholeComparison K) (g : RealizesKernel Q e f i K) :
    VerifiedBit K (CompactMetric Q e f) ∧
    VerifiedBit K (∀ bits : Nat → Bool, (∀ n, bits n = false) ∨ ¬ (∀ n, bits n = false)) ∧
    VerifiedBit K (∀ bits : Nat → Bool, ∃ b, ReadsBit K (∀ n, bits n = false) b) ∧
    VerifiedBit K (∀ P : Prop, VerifiedBit K P ↔ P) ∧
    VerifiedBit K (∀ P : Prop, P → ∀ (Y : Type) (T : Y → Y → Y → Prop),
      WholeComparison T → (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T P) := by
  obtain ⟨_,r,_⟩ := realization_marks w g
  have s := r.source
  have wl := realization_wlpo w g
  exact ⟨(s.verified _).mpr (realized_metric w g),(s.verified _).mpr wl,
    (s.verified _).mpr ((binary_readability_iff s).mpr wl),
    (s.verified _).mpr s.verified,(s.verified _).mpr record_in_solutions⟩

#print axioms record_in_solutions
#print axioms existence_requires_decision
#print axioms realized_readback
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.FieldModel
open ClaudeModel
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile (RealizesKernel)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

theorem no_grid_repair :
    let P := Links constructedTable
    ∀ i, ¬ Restore (meaning P pe pf i) 1 ∧ ¬ NativeIncidenceDiagram.PointGround P pe pf i := by
  intro P i
  obtain ⟨r,eq⟩ := model_return Extension
  have twin := gap_twin (model_tests Extension) eq (model_twin Extension)
  have no : ¬ Restore (meaning P pe pf i) 1 :=
    fun grid => (failed_equations pf i).2.2.1 ((restore_grid_source_iff r.source twin).mp grid)
  exact ⟨no,fun v => no (restore_grid_point_iff.mpr (fun _ => v))⟩

theorem recorded_failure :
    VerifiedBit constructedTable (∀ i, ¬ Restore (meaning (Links constructedTable) pe pf i) 1) ∧
    VerifiedBit constructedTable
      ((∃ (X : Type) (K : X → X → X → Prop), WholeComparison K ∧
        ∃ Q e f i, RealizesKernel Q e f i K) →
        ∀ bits : Nat → Bool, (∀ n, bits n = false) ∨ ¬ (∀ n, bits n = false)) :=
  ⟨verify_proof _ (fun i => (no_grid_repair i).1),verify_proof _ existence_requires_decision⟩

#print axioms no_grid_repair
#print axioms recorded_failure
end Concise.FieldModel
