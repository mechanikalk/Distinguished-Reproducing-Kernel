import ProbeSharp
import ProbeWitness

/- Read back the criterion in every realization and the boundary in
   the constructed model. Neither step invokes a family classification. -/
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

namespace Probes
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

theorem recorded_criterion :
    ∀ (X : Type) (K : X → X → X → Prop), WholeComparison K →
      (∃ Q e f i, RealizesKernel Q e f i K) →
      VerifiedBit K (∀ (Y : Type) (F : Y → Y → Y),
        Tested F ↔ Flow.ClosedTable (Entries F) ∧ WholeComparison (Entries F)) :=
  record_in_solutions _ (fun _ => intrinsic_criterion)

theorem tested_readback {F : X → X → X} (a : Tested F) :
    VerifiedBit (Entries F) (Tested F) ∧
    VerifiedBit (Entries F) (Flow.ClosedTable (Entries F) ∧ WholeComparison (Entries F)) ∧
    ∃ e f o i, let K := Entries F
      let P := Links K
      ReturnsAt K e f o ∧ VerifiedBit K (Basis.Full P e f i) ∧
      VerifiedBit K (Restore (meaning P e f i) 1) ∧
      VerifiedBit K (∀ j, unionMeaning P e f i j) ∧
      VerifiedBit K (∀ n, (levels P e f i n).assertion P e f i) := by
  have d := (intrinsic_criterion F).mp a
  obtain ⟨e,f,o,i,r,t⟩ := closed_return_iff.mp d
  have b := (repaired_full r).mpr t
  have h := b.intrinsic.inputs
  obtain ⟨s,u⟩ := (three_iff_contact r).mp h
  obtain ⟨all,_,_,_,levels⟩ := checked_recovery r s u
  have v := r.source.verified
  exact ⟨(v _).mpr a,(v _).mpr d,e,f,o,i,r,(v _).mpr b,(v _).mpr t.2.1,(v _).mpr all,levels⟩

#print axioms recorded_criterion
#print axioms tested_readback
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

namespace Concise.FieldModel
open ClaudeModel
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes

theorem probe_boundary :
    ∃ (X : Type) (F G : X → X → X) (e f o : X),
      let K := Entries F
      let P := Links K
      Partners K (Entries G) e f o ∧ WholeComparison K ∧ CentreRoots K ∧
      OrbitSource K e f o ∧ HasReturn P K e f o ∧
      OneReading P e f o (RowQuadrance P e f o) ∧
      (∀ i, ¬ Restore (meaning P e f i) 1) ∧ ¬ Tested F ∧ ¬ Flow.ClosedTable K := by
  obtain ⟨_,w,roots,r,twin,_,miss,nc⟩ := function_gap
  exact ⟨Pt Extension,compactPoint,reciprocalPoint,pe,pf,po,function_partners,w,roots,
    r.source,(orbit_selection.mp r).2.1,phase_reading_symmetry r.source roots twin,miss,
    fun a => nc ((intrinsic_criterion _).mp a).1,nc⟩

theorem recorded_probe_boundary :
    VerifiedBit constructedTable (∃ (X : Type) (F G : X → X → X) (e f o : X),
      let K := Entries F
      let P := Links K
      Partners K (Entries G) e f o ∧ WholeComparison K ∧ CentreRoots K ∧
      OrbitSource K e f o ∧ HasReturn P K e f o ∧
      OneReading P e f o (RowQuadrance P e f o) ∧
      (∀ i, ¬ Restore (meaning P e f i) 1) ∧ ¬ Tested F ∧ ¬ Flow.ClosedTable K) ∧
    VerifiedBit constructedTable (∀ (X : Type) (F : X → X → X),
      Tested F ↔ Flow.ClosedTable (Entries F) ∧ WholeComparison (Entries F)) :=
  ⟨verify_proof _ probe_boundary,verify_proof _ (fun _ => intrinsic_criterion)⟩

#print axioms probe_boundary
#print axioms recorded_probe_boundary
end Concise.FieldModel
