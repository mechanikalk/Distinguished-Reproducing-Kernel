import AlignRepair

/- Return the classification and its conditions as propositions in each
   selected compact table. Check the same general proof on a concrete
   table which fails the analytic condition. -/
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

theorem compact_readback (d : Flow.ClosedTable K) (w : WholeComparison K) :
    VerifiedBit K (Flow.ClosedTable K ∧ WholeComparison K ∧ ¬ Pole K) ∧
    VerifiedBit K (∀ (Y : Type) (T : Y → Y → Y → Prop), Flow.ClosedTable T →
      WholeComparison T → ∃ G : X → Y → Prop, (∀ x, ∃ p, G x p) ∧ (∀ p, ∃ x, G x p) ∧
        ∀ x y z p q t, G x p → G y q → G z t → (K x y z ↔ T p q t)) ∧
    ∃ e f o i, let P := Links K
      ReturnsAt K e f o ∧ VerifiedBit K (Basis.Full P e f i) ∧
      VerifiedBit K (InfiniteEquation (unionMeaning P e f i)) ∧
      VerifiedBit K (∀ j, unionMeaning P e f i j) ∧
      VerifiedBit K (∀ n, (levels P e f i n).assertion P e f i) := by
  obtain ⟨e,f,o,i,r,t⟩ := closed_return_iff.mp ⟨d,w⟩
  have a := (repaired_full r).mpr t
  have h := a.intrinsic.inputs
  obtain ⟨s,u⟩ := (three_iff_contact r).mp h
  obtain ⟨all,_,_,_,levels⟩ := checked_recovery r s u
  have v := r.source.verified
  exact ⟨(v _).mpr ⟨d,w,whole_no_pole w⟩,(v _).mpr (fun _ _ => compact_unique d w),
    e,f,o,i,r,(v _).mpr a,(v _).mpr (solution_projects.mpr h.membership),(v _).mpr all,levels⟩

theorem recorded_selection :
    ∀ (X : Type) (K : X → X → X → Prop), WholeComparison K →
      (∃ Q e f i, RealizesKernel Q e f i K) →
      VerifiedBit K (∀ (Y : Type) (T : Y → Y → Y → Prop), Flow.ClosedTable T →
        (WholeComparison T ↔ ¬ Pole T)) :=
  record_in_solutions _ (fun _ _ => closed_whole_iff)

#print axioms recorded_selection
#print axioms compact_readback
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.FieldModel
open NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

theorem whole_without_closure :
    WholeComparison constructedTable ∧ ¬ Seed.Pole constructedTable ∧
    ¬ Flow.ClosedTable constructedTable := by
  refine ⟨constructed_whole,whole_no_pole constructed_whole,?_⟩
  intro closed
  obtain ⟨_,_,_,_,g,_⟩ := closed_whole_realized.mp ⟨closed,constructed_whole⟩
  exact no_extension_realization ⟨_,_,_,_,g⟩

theorem recorded_boundary :
    VerifiedBit constructedTable (WholeComparison constructedTable ∧ ¬ Seed.Pole constructedTable ∧
      ¬ Flow.ClosedTable constructedTable) ∧
    VerifiedBit constructedTable (∀ (X : Type) (K : X → X → X → Prop),
      Flow.ClosedTable K → (WholeComparison K ↔ ¬ Seed.Pole K)) :=
  ⟨verify_proof _ whole_without_closure,verify_proof _ (fun _ _ => closed_whole_iff)⟩

#print axioms whole_without_closure
#print axioms recorded_boundary
end Concise.FieldModel
