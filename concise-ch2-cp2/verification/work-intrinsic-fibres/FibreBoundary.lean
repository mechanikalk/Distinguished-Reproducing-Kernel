import FibreSelection

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes
open NativeIncidencePlane (Plus Times)
open Fibres

/- On the explicit periodic model, even the live test fails. The
   result concerns the displayed frame, and the orientation is arbitrary. -/
theorem fibre_boundary :
    ∃ (X : Type) (F G : X → X → X) (e f o : X),
      let K := Entries F
      let P := Links K
      Partners K (Entries G) e f o ∧ WholeComparison K ∧ CentreRoots K ∧
      ReturnsAt K e f o ∧ Readings.Periodic P e f ∧ ¬ Meets P e f ∧
      (∀ d : DualTests P e f o, let p := d.1.geometry.spine
        ∀ j, ¬ Three (FlagPlane P e f) (east p) (north p) j) := by
  obtain ⟨X,F,G,e,f,o,pair,whole,roots,r,periodic,_,_,miss,_⟩ := contact_boundary
  have bad : ¬ Meets (Links (Entries F)) e f :=
    fun h => miss ((readable_iff (entries_read F)).mp (frame_returns.mpr ⟨r,h⟩))
  exact ⟨X,F,G,e,f,o,pair,whole,roots,r,periodic,bad,
    fun d j t => bad ((meets_iff d).mpr ⟨j,t⟩)⟩

theorem recorded_fibre_boundary : VerifiedBit constructedTable (
    ∃ (X : Type) (F G : X → X → X) (e f o : X),
      let K := Entries F
      let P := Links K
      Partners K (Entries G) e f o ∧ WholeComparison K ∧ CentreRoots K ∧
      ReturnsAt K e f o ∧ Readings.Periodic P e f ∧ ¬ Meets P e f ∧
      (∀ d : DualTests P e f o, let p := d.1.geometry.spine
        ∀ j, ¬ Three (FlagPlane P e f) (east p) (north p) j)) :=
  verify_proof _ fibre_boundary

#print axioms fibre_boundary
#print axioms recorded_fibre_boundary
end Concise.FieldModel
