import ReadingOrdered
import ReadingBoundary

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
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- The universal proof can itself be recorded in any realized solution.
   The antecedents of that proof remain inside the proposition. -/
theorem recorded_readings :
    ∀ (X : Type) (K : X → X → X → Prop), WholeComparison K →
      (∃ Q e f i, RealizesKernel Q e f i K) →
      VerifiedBit K (∀ (Y : Type) (T : Y → Y → Y → Prop),
        Selected T ↔ Flow.ClosedTable T ∧ WholeComparison T) :=
  record_in_solutions _ (fun _ => Readings.selection)

theorem selected_readback (a : Selected K) :
    VerifiedBit K (Selected K) ∧
    VerifiedBit K (Flow.ClosedTable K ∧ WholeComparison K) ∧
    ∃ e f o i, let P := Links K
      ReturnsAt K e f o ∧ VerifiedBit K (Basis.Full P e f i) ∧
      VerifiedBit K (Restore (meaning P e f i) 1) ∧
      VerifiedBit K (∀ j, unionMeaning P e f i j) ∧
      VerifiedBit K (∀ n, (levels P e f i n).assertion P e f i) := by
  have d := (Readings.selection K).mp a
  obtain ⟨e,f,o,i,r,t⟩ := closed_return_iff.mp d
  have b := (repaired_full r).mpr t
  have h := b.intrinsic.inputs
  obtain ⟨s,u⟩ := (three_iff_contact r).mp h
  obtain ⟨all,_,_,_,levels⟩ := checked_recovery r s u
  have v := r.source.verified
  exact ⟨(v _).mpr a,(v _).mpr d,e,f,o,i,r,(v _).mpr b,(v _).mpr t.2.1,(v _).mpr all,levels⟩

#print axioms recorded_readings
#print axioms selected_readback
end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
