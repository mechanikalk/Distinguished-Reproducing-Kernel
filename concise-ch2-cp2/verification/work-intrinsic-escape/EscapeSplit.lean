import EscapeBoundary
import EscapeContact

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

theorem responses_split :
    let K := Entries (compactPoint (F:=Extension))
    let P := Links K
    SingleContact K pe pf ∧
    (∀ U, PairedRun P pe pf U → ∀ y a b,
      ReplyAt K pe U y a → ReplyAt K pe U y b → a=b) ∧
    (∃ U, PairedRun P pe pf U ∧ ∀ y a, ¬ ReplyAt K pe U y a) ∧
    ∃ x y, Radial P pe x ∧ Radial P pe y ∧ P x y ∧
      ∀ U, PairedRun P pe pf U → ∀ c,
        ¬ (K x y c ∧ ReplyAt K pe U x c) ∧ ¬ (K y x c ∧ ReplyAt K pe U y c) := by
  intro K P
  have r := function_gap.2.2.2.1
  have u := stationary_unit model_edges
  obtain ⟨i,gi,_⟩ := real_basic model_edges
  obtain ⟨V,t,_,miss,_⟩ := all_rows_fail
  obtain ⟨x,y,rx,ry,edge,h⟩ := missed_pair model_edges
  refine ⟨(contact_iff r).mpr ⟨⟨i,gi⟩,u⟩,fun _ run _ _ _ => partial_row r u run,
    ⟨V,t,miss⟩,x,y,rx,ry,edge,?_⟩
  intro U s c
  have rev := r.source.diagonal.tests.1.geometry.spine.symmetric edge
  constructor
  · rintro ⟨k,z,hit,ans⟩
    exact (h U s).2 (same_entry r ry rx edge s hit k ans ▸ hit)
  rintro ⟨k,z,hit,ans⟩
  exact (h U s).1 (same_entry r rx ry rev s hit k ans ▸ hit)

theorem recorded_split : VerifiedBit constructedTable (
    let K := Entries (compactPoint (F:=Extension))
    let P := Links K
    SingleContact K pe pf ∧
    (∀ U, PairedRun P pe pf U → ∀ y a b,
      ReplyAt K pe U y a → ReplyAt K pe U y b → a=b) ∧
    (∃ U, PairedRun P pe pf U ∧ ∀ y a, ¬ ReplyAt K pe U y a) ∧
    ∃ x y, Radial P pe x ∧ Radial P pe y ∧ P x y ∧
      ∀ U, PairedRun P pe pf U → ∀ c,
        ¬ (K x y c ∧ ReplyAt K pe U x c) ∧ ¬ (K y x c ∧ ReplyAt K pe U y c)) :=
  verify_proof _ responses_split

theorem recorded_obstructions : VerifiedBit constructedTable (
    let K := Entries (compactPoint (F:=Extension))
    let P := Links K
    SingleContact K pe pf ∧
    (∀ U, PairedRun P pe pf U → ∀ y a b,
      ReplyAt K pe U y a → ReplyAt K pe U y b → a=b) ∧
    (∃ U, PairedRun P pe pf U ∧ ∀ y a, ¬ ReplyAt K pe U y a) ∧
    ∃ x y, Radial P pe x ∧ Radial P pe y ∧ P x y ∧
      ∀ U, PairedRun P pe pf U → ∀ c,
        ¬ (K x y c ∧ ReplyAt K pe U x c) ∧ ¬ (K y x c ∧ ReplyAt K pe U y c)) ∧ VerifiedBit constructedTable (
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
  ⟨recorded_split,recorded_boundary⟩

#print axioms responses_split
#print axioms recorded_split
#print axioms recorded_obstructions
end Escape
end Concise.FieldModel
