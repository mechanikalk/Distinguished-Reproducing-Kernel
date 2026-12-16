import CrossSelect
import CrossPowers

/-! Read back the geometric tests, their simultaneous application and
the verified boundary on the explicit table. -/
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

theorem recorded_cross_selection :
    ∀ (X : Type) (K : X → X → X → Prop), WholeComparison K →
      (∃ Q e f i, RealizesKernel Q e f i K) →
      VerifiedBit K (∀ (Y : Type) (T : Y → Y → Y → Prop) e f o i,
        let P := Links T
        OrbitSource T e f o → TwinRepresentative P e f → Restore (meaning P e f i) 1 →
          (Agree T (CrossDual P e f true) ↔
            HasReturn P T e f o ∧ ∀ u v, T e e u → T e e v → u=v)) :=
  record_in_solutions _ (fun _ _ _ _ _ _ => cross_selection)

theorem cross_readback (d : Flow.ClosedTable K) (w : WholeComparison K) :
    ∃ e f o i, let P := Links K
      ReturnsAt K e f o ∧ VerifiedBit K (Basis.Full P e f i) ∧
      VerifiedBit K (Agree K (CrossDual P e f true)) ∧
      VerifiedBit K (∀ x y, ∃ z, CrossAt P x y z ∧ ∀ u, CrossAt P x y u → SameRow P u z) ∧
      VerifiedBit K (∀ a, ∃ x, CrossValue P e f i a x ∧ ∀ y, CrossValue P e f i a y → y=x) ∧
      VerifiedBit K (∀ x y z, (CrossAdd P e f x y z ↔ Plus P e f x y z) ∧
        (CrossMul P e f x y z ↔ Times P e f x y z)) := by
  obtain ⟨e,f,o,i,r,t⟩ := closed_return_iff.mp ⟨d,w⟩
  have a := (repaired_full r).mpr t
  have v := r.source.verified
  have g := cross_return r t.1 t.2.1
  have h := a.intrinsic.inputs
  have sw := r.spine.sweep
  exact ⟨e,f,o,i,r,(v _).mpr a,(v _).mpr g.2.2.1,(v _).mpr g.1,(v _).mpr g.2.1,
    (v _).mpr (fun _ _ _ => ⟨cross_add_iff h sw,cross_mul_iff h sw⟩)⟩

#print axioms recorded_cross_selection
#print axioms cross_readback
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.FieldModel
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

theorem recorded_cross_boundary :
    VerifiedBit constructedTable (WholeComparison constructedTable ∧
      ¬ ∃ e f i, Basis.Full (Links constructedTable) e f i ∧
        Seed.Agree constructedTable (CrossDual (Links constructedTable) e f true)) ∧
    VerifiedBit constructedTable (∀ (X : Type) (Q : X → X → Prop) e f i (B : X → X → X),
      Three Q e f i → Crossing Q B → Basis.Full Q e f i) := by
  refine ⟨verify_proof _ ⟨constructed_whole,fun g =>
    whole_without_closure.2.2 (cross_compact_iff.mpr g).1⟩,
    verify_proof _ (fun _ _ _ _ _ _ => crossing_full)⟩

#print axioms recorded_cross_boundary
end Concise.FieldModel
