import ReleaseReturn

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
open NativeIncidenceDiagram.LocalBook.Profile.Flow
open Release

theorem growing_pair (F : Type) [Fld F] :
    let K := Entries (compactPoint (F:=F))
    ReturnsAt K pe pf po ∧ Partners K (Dual Q pe false) pe pf po ∧
    WholeComparison K ∧ IntrinsicChart K pe pf po ∧ PointLogic K ∧
    Expands K K ∧ VerifiedBit K (Expands K K) ∧ ∀ L, FullReply K L → Expands K L := by
  intro K
  have r := (ReflectionExamples.model_frame F).1
  have w := datum_full r.datum
  exact ⟨r,Euclid.dual_pair F,w,r.source.intrinsic_chart,r.source.point_logic,reflects w⟩

/-- Finite growth, including the signed companion, is compatible with
    failure of total convergence on the countable complex tower. -/
theorem growing_incomplete :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    WholeComparison K ∧ Partners K (Dual Q pe false) pe pf po ∧
    Expands K K ∧ VerifiedBit K (Expands K K) ∧
    ¬ ClosedTable K ∧ ¬ Contact.Test (Links K) pe pf ∧ ¬ Repeat.Law K pe pf po := by
  intro K
  obtain ⟨_,pd,w,_,_,g,v,_⟩ := growing_pair Euclid.Complex
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,no,_⟩ := Euclid.copies_without_centres
  have miss := Euclid.failed_contact.2.2.1
  exact ⟨w,pd,g,v,no,miss,fun law =>
    miss ((Contact.criterion _).mpr ⟨po,K,fun _ _ => Iff.rfl,law⟩).1⟩

/-- A real Pythagorean carrier supplies the same growth test while
    failing the phase matching condition. -/
theorem growing_real :
    let K := Entries (compactPoint (F:=Ground))
    WholeComparison K ∧ Partners K (Dual Q pe false) pe pf po ∧
    Expands K K ∧ ¬ matched (ReflectionExamples.modelStage Ground) := by
  intro K
  obtain ⟨_,pd,w,_,_,g,_⟩ := growing_pair Ground
  exact ⟨w,pd,g,ReflectionExamples.no_ground⟩

theorem record_complex (P : Prop) (p : P) :
    VerifiedBit (Entries (compactPoint (F:=Euclid.Complex))) P :=
  Release.record P p _ _ growing_incomplete.1

theorem recorded_growth :
    let result := ∀ {X : Type} {K : X → X → X → Prop},
      WholeComparison K ↔ ∃ L, FullReply K L ∧ Expands K L
    VerifiedBit constructedTable result ∧
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T result := by
  intro result
  have h : result := @Release.one_reply
  exact ⟨verify_proof _ h,record_in_solutions _ h⟩

#print axioms growing_pair
#print axioms growing_incomplete
#print axioms growing_real
#print axioms record_complex
#print axioms recorded_growth
end Concise.FieldModel
