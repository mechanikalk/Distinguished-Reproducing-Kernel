import MarkLocal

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
namespace Marks

open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Marks
open Probes (Entries)

/- Intersections determine at most one mark. The escaping stream has
   none, and a separate axial contact is missed in both directions. -/
theorem mark_gap :
    let K := Entries (compactPoint (F:=Extension))
    let P := Links K
    Partners K (Entries reciprocalPoint) pe pf po ∧ WholeComparison K ∧ CentreRoots K ∧
    ReturnsAt K pe pf po ∧ Readings.Periodic P pe pf ∧
    (∀ U, PairedRun P pe pf U → ∀ y z, Tracks P pe U y → Tracks P pe U z → y=z) ∧
    (∃ U, PairedRun P pe pf U ∧ ∀ y, ¬ Tracks P pe U y) ∧
    (∃ x y, Radial P pe x ∧ Radial P pe y ∧ P x y ∧
      ∀ U, PairedRun P pe pf U → ¬ Tracks P pe U x ∧ ¬ Tracks P pe U y) ∧
    ¬ Flow.ClosedTable K := by
  intro K P
  obtain ⟨partners,whole,roots,r,per,unit,⟨V,runV,miss,_⟩,⟨a,b,ra,rb,edge,lost⟩,
    _,_,_,_,_,_,_,openTable⟩ := Escape.exact_boundary
  have d := r.source.diagonal.tests
  refine ⟨partners,whole,roots,r,per,?_,⟨V,runV,?_⟩,⟨a,b,ra,rb,edge,?_⟩,openTable⟩
  · intro U run y z ty tz
    obtain ⟨ry,x,rx,yx,hx⟩ := (tracks_iff d).mp ty
    obtain ⟨rz,w,_,zw,hw⟩ := (tracks_iff d).mp tz
    obtain rfl := Escape.at_most_one d unit run hx hw
    exact Marks.unique d rx ry rz (Marks.reverse d yx) (Marks.reverse d zw)
  · intro y ty
    obtain ⟨_,x,_,_,hx⟩ := (tracks_iff d).mp ty
    exact miss x hx
  · intro U run
    have tag : Tag P a b := .inl edge
    exact ⟨fun t => (lost U run).2 ((by_tag d ra rb tag).mp t),
      fun t => (lost U run).1 ((by_tag d rb ra (Marks.reverse d tag)).mp t)⟩

theorem recorded_gap : VerifiedBit constructedTable (
    let K := Entries (compactPoint (F:=Extension))
    let P := Links K
    Partners K (Entries reciprocalPoint) pe pf po ∧ WholeComparison K ∧ CentreRoots K ∧
    ReturnsAt K pe pf po ∧ Readings.Periodic P pe pf ∧
    (∀ U, PairedRun P pe pf U → ∀ y z, Tracks P pe U y → Tracks P pe U z → y=z) ∧
    (∃ U, PairedRun P pe pf U ∧ ∀ y, ¬ Tracks P pe U y) ∧
    (∃ x y, Radial P pe x ∧ Radial P pe y ∧ P x y ∧
      ∀ U, PairedRun P pe pf U → ¬ Tracks P pe U x ∧ ¬ Tracks P pe U y) ∧
    ¬ Flow.ClosedTable K) :=
  verify_proof _ mark_gap

#print axioms mark_gap
#print axioms recorded_gap
end Marks
end Concise.FieldModel
