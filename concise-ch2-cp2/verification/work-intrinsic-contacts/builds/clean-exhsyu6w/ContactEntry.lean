import ContactUnique
import ContactBoundary
import ContactSigns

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

namespace ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- The rule asserting existence equivalence is itself recorded in
   every whole realization. This does not supply either inhabitant. -/
theorem recorded_existence :
    ∀ (X : Type) (K : X → X → X → Prop), WholeComparison K →
      (∃ Q e f i, RealizesKernel Q e f i K) →
      VerifiedBit K (
        (∃ (X : Type) (K : X → X → X → Prop) (e f o : X), Conditions K e f o) ↔
        ∃ (Y : Type) (T : Y → Y → Y → Prop), Flow.ClosedTable T ∧ WholeComparison T) :=
  record_in_solutions _ ContactsTest.existence_iff

/- Return the grid, every finite rule level, the full equation and
   closure on the lifted graph to the original comparison table. -/
theorem readback (w : Conditions K e f o) :
    let P := Links K
    let π : Flag P e f → X := Flag.point
    let T := Table K π
    VerifiedBit K (Conditions K e f o) ∧ VerifiedBit K (WholeComparison K) ∧
    VerifiedBit K (Flow.ClosedTable T ∧ WholeComparison T) ∧
    VerifiedBit T (Conditions K e f o) ∧
    VerifiedBit K (∀ s, let J := Table (Dual P e s) π
      Flow.ClosedTable J ∧ (WholeComparison J ↔ s=true)) ∧
    ∃ a b i, let R := FlagPlane P e f
      VerifiedBit K (Basis.Full R a b i) ∧ VerifiedBit K (Restore (meaning R a b i) 1) ∧
      VerifiedBit K (InfiniteEquation (unionMeaning R a b i)) ∧
      VerifiedBit K (∀ n, (levels R a b i n).assertion R a b i) := by
  intro P π T
  obtain ⟨_,original,d,v,a,b,i,full,_⟩ := reproduce w
  obtain ⟨_,_,_,_,r,_⟩ := (closed_return_iff (K:=T)).mp ⟨d,v⟩
  have record := w.1.verified
  have g : RowGraph P e f o (RowQuadrance P e f o) := .inl fun _ _ _ => Iff.rfl
  have signs := flag_signs w.1.diagonal.tests g w.2.2.2.1 w.2.2.2.2
  have h := full.intrinsic.inputs
  exact ⟨(record _).mpr w,(record _).mpr original,(record _).mpr ⟨d,v⟩,
    (r.source.verified _).mpr w,(record _).mpr signs,a,b,i,(record _).mpr full,
    (record _).mpr h.2.1,(record _).mpr (solution_projects.mpr h.membership),
    (record _).mpr (fun n => (adequate _ _ _ _ n).justified h)⟩

#print axioms recorded_existence
#print axioms readback
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
