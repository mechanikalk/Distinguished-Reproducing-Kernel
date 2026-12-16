import MarkSelection
import MarkGap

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

namespace Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)


theorem exists_marks :
    (∃ (X : Type) (F : X → X → X) (e f o : X), MarkTest (Entries F) e f o) ↔
    ∃ (Y : Type) (G : Y → Y → Y), Flow.ClosedTable (Entries G) ∧ WholeComparison (Entries G) := by
  apply Iff.trans _ function_existence
  constructor
  · rintro ⟨_,_,_,_,_,w⟩
    exact ⟨_,_,_,_,_,to_frame.mp w⟩
  rintro ⟨_,_,_,_,_,w⟩
  exact ⟨_,_,_,_,_,to_frame.mpr w⟩

theorem recorded_marks :
    ∀ (X : Type) (K : X → X → X → Prop), WholeComparison K →
      (∃ Q e f i, RealizesKernel Q e f i K) →
      VerifiedBit K (
        (∃ (X : Type) (F : X → X → X) (e f o : X), MarkTest (Entries F) e f o) ↔
        ∃ (Y : Type) (G : Y → Y → Y), Flow.ClosedTable (Entries G) ∧ WholeComparison (Entries G)) :=
  record_in_solutions _ exists_marks

theorem returns_again (F : X → X → X) (w : MarkTest (Entries F) e f o) :
    let K := Entries F
    let p := w.1.diagonal.tests.1.geometry.spine
    let G := flag_function F (frame_returns.mp (to_frame.mp w)).1
    let T := Entries G
    MarkTest T (east p) (north p) (center p) ∧
      VerifiedBit K (MarkTest T (east p) (north p) (center p)) ∧
      VerifiedBit T (MarkTest K e f o) ∧ VerifiedBit T (WholeComparison T ∧ Flow.ClosedTable T) ∧
      ∃ j, let P := Links T
        VerifiedBit T (InfiniteEquation (unionMeaning P (east p) (north p) j)) ∧
        VerifiedBit T (∀ n, (levels P (east p) (north p) j n).assertion P (east p) (north p) j) := by
  intro K p G T
  obtain ⟨v,_,⟨i,b⟩,_,both⟩ := return_section F (to_frame.mp w)
  have next := to_frame.mpr v
  have c := v.1.verified
  have t := b.intrinsic.inputs
  exact ⟨next,(w.1.verified _).mpr next,(c _).mpr w,(c _).mpr both,i,
    (c _).mpr (solution_projects.mpr t.membership),
    (c _).mpr (fun n => (adequate _ _ _ _ n).justified t)⟩

#print axioms exists_marks
#print axioms recorded_marks
#print axioms returns_again
end Marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
