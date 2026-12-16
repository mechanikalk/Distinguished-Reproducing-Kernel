import FibreBoundary
import FibreReturn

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

namespace Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

theorem recorded_function_existence :
    ∀ (X : Type) (K : X → X → X → Prop), WholeComparison K →
      (∃ Q e f i, RealizesKernel Q e f i K) →
      VerifiedBit K (
        (∃ (X : Type) (F : X → X → X) (e f o : X), FrameTest (Entries F) e f o) ↔
          ∃ (Y : Type) (G : Y → Y → Y), Flow.ClosedTable (Entries G) ∧ WholeComparison (Entries G)) :=
  record_in_solutions _ function_existence

/- Record the tests, their recovery at the next frame, and all
   finite levels on the returned table. Each assertion is proved first. -/
theorem record_return (F : X → X → X) (w : FrameTest (Entries F) e f o) :
    let K := Entries F
    let p := w.1.diagonal.tests.1.geometry.spine
    let T := Entries (flag_function F (frame_returns.mp w).1)
    let P := Links T
    VerifiedBit K (FrameTest K e f o) ∧ VerifiedBit K (FrameTest T (east p) (north p) (center p)) ∧
      VerifiedBit T (FrameTest K e f o) ∧ VerifiedBit T (FrameTest T (east p) (north p) (center p)) ∧
      VerifiedBit K (WholeComparison T ∧ Flow.ClosedTable T) ∧ VerifiedBit T (UnitStreams (Links K) e) ∧
      ∃ j, VerifiedBit T (Basis.Full P (east p) (north p) j) ∧
        VerifiedBit T (InfiniteEquation (unionMeaning P (east p) (north p) j)) ∧
        VerifiedBit T (∀ n, (levels P (east p) (north p) j n).assertion P (east p) (north p) j) := by
  intro K p T P
  obtain ⟨v,_,⟨j,b⟩,_,full⟩ := return_section F w
  have a := w.1.verified
  have c := v.1.verified
  have u := ((readable_iff (entries_read F)).mp w).2.2.2.1
  have h := b.intrinsic.inputs
  exact ⟨(a _).mpr w,(a _).mpr v,(c _).mpr w,(c _).mpr v,(a _).mpr full,(c _).mpr u,
    j,(c _).mpr b,(c _).mpr (solution_projects.mpr h.membership),
    (c _).mpr (fun n => (adequate _ _ _ _ n).justified h)⟩

#print axioms recorded_function_existence
#print axioms record_return
end Fibres
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
