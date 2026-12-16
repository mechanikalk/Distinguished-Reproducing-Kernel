import EscapeMiss
import EscapeReturn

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

open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Escape
open Probes (Entries)
open ContactsTest (ColumnWitness Columns UnitStreams)

/- One functional comparison, one set of marks and two distinct
   failures. Separation and every negative column test hold. -/
theorem exact_boundary :
    let K := Entries (compactPoint (F:=Extension))
    let P := Links K
    let A := RowQuadrance P pe pf po
    Partners K (Entries reciprocalPoint) pe pf po ∧ WholeComparison K ∧ CentreRoots K ∧
    ReturnsAt K pe pf po ∧ Readings.Periodic P pe pf ∧
    (∀ x, Intersects P pe (Basis.Still P pe pe) x → x=pe) ∧
    (∃ U, PairedRun P pe pf U ∧ (∀ x, ¬ Intersects P pe U x) ∧
      (∀ y a, ¬ ReplyAt K pe U y a) ∧ ∀ x y, ¬ Replayed K pe pf x y) ∧
    (∃ x y, Radial P pe x ∧ Radial P pe y ∧ P x y ∧
      ∀ U, PairedRun P pe pf U → ¬ Intersects P pe U x ∧ ¬ Intersects P pe U y) ∧
    (∀ y, ColumnWitness P pe pf A y) ∧ Columns P pe pf A ∧ Readings.Contacts P pe A ∧
    ¬ Readings.Recurrent P pe A ∧ ¬ UnitStreams P pe ∧ ¬ EdgeReturn K pe pf ∧
    ¬ Fibres.Meets P pe pf ∧ ¬ Flow.ClosedTable K := by
  intro K P A
  obtain ⟨_,whole,roots,r,twin,_,_,openTable⟩ := function_gap
  have d := r.source.diagonal.tests
  have rows : RowGraph P pe pf po A := .inl fun _ _ _ => Iff.rfl
  obtain ⟨_,_,gi⟩ := phase_tests_iff.mp ((centre_roots_iff r.source).mp roots)
  have per := Readings.twin_periodic d.1.geometry r.source.diagonal.order gi twin
  have lost := escape_run model_edges
  obtain ⟨each,columns,contacts,recurs,unit⟩ := EscapeVeto.veto d rows lost
  have fail : ¬ Fibres.Meets P pe pf := by
    obtain ⟨U,run,none⟩ := lost
    intro h
    obtain ⟨x,t⟩ := h.1 U run
    exact none x t
  exact ⟨function_partners,whole,roots,r,per,stationary_unit model_edges,
    all_rows_fail,missed_pair model_edges,each,columns,contacts,recurs,unit,
    fun a => fail (force_meets r a),fail,openTable⟩

theorem recorded_boundary : VerifiedBit constructedTable (
    let K := Entries (compactPoint (F:=Extension))
    let P := Links K
    let A := RowQuadrance P pe pf po
    Partners K (Entries reciprocalPoint) pe pf po ∧ WholeComparison K ∧ CentreRoots K ∧
    ReturnsAt K pe pf po ∧ Readings.Periodic P pe pf ∧
    (∀ x, Intersects P pe (Basis.Still P pe pe) x → x=pe) ∧
    (∃ U, PairedRun P pe pf U ∧ (∀ x, ¬ Intersects P pe U x) ∧
      (∀ y a, ¬ ReplyAt K pe U y a) ∧ ∀ x y, ¬ Replayed K pe pf x y) ∧
    (∃ x y, Radial P pe x ∧ Radial P pe y ∧ P x y ∧
      ∀ U, PairedRun P pe pf U → ¬ Intersects P pe U x ∧ ¬ Intersects P pe U y) ∧
    (∀ y, ColumnWitness P pe pf A y) ∧ Columns P pe pf A ∧ Readings.Contacts P pe A ∧
    ¬ Readings.Recurrent P pe A ∧ ¬ UnitStreams P pe ∧ ¬ EdgeReturn K pe pf ∧
    ¬ Fibres.Meets P pe pf ∧ ¬ Flow.ClosedTable K) :=
  verify_proof _ exact_boundary

#print axioms exact_boundary
#print axioms recorded_boundary
end Escape
end Concise.FieldModel
