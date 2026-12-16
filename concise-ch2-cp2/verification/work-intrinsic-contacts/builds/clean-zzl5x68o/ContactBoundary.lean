import ContactSolution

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
open ContactsTest

/- Even passing to the flags of the displayed frame cannot repair the
   missing comparison. This obstruction involves both infinite tests. -/
theorem contact_boundary :
    ∃ (X : Type) (F G : X → X → X) (e f o : X),
      let K := Entries F
      let P := Links K
      let A := RowQuadrance P e f o
      Partners K (Entries G) e f o ∧ WholeComparison K ∧ CentreRoots K ∧
      ReturnsAt K e f o ∧ Readings.Periodic P e f ∧
      (∃ x, x≠o ∧ Readings.Reading A x x ∧ Readings.Reading A o o ∧
        (∃ t, Plus P e f e e t ∧ Times P e f x x t) ∧ ¬ Compares P e o x) ∧
      ¬ (UnitStreams P e ∧ Columns P e f A) ∧ ¬ Conditions K e f o ∧
      (∀ d : DualTests P e f o, let p := d.1.geometry.spine
        ∀ i, ¬ Basis.Full (FlagPlane P e f) (east p) (north p) i) := by
  obtain ⟨X,F,G,e,f,o,pair,whole,roots,r,periodic,sq,_,miss,_⟩ := reading_boundary
  let K := Entries F
  let P := Links K
  let A := RowQuadrance P e f o
  have g : RowGraph P e f o A := .inl fun _ _ _ => Iff.rfl
  have no : ¬ (UnitStreams P e ∧ Columns P e f A) :=
    fun v => miss (plane_distinguishes r.source.diagonal.tests g v.1 v.2)
  obtain ⟨x,ne,ax,ao,pow,bad,_⟩ := sq
  exact ⟨X,F,G,e,f,o,pair,whole,roots,r,periodic,⟨x,ne,ax,ao,pow,bad⟩,no,
    fun w => no w.2.2.2,fun d i b => no ((ContactsTest.plane_iff d g).mpr ⟨i,b⟩)⟩

theorem recorded_contact_boundary :
    VerifiedBit constructedTable (∃ (X : Type) (F G : X → X → X) (e f o : X),
      let K := Entries F
      let P := Links K
      let A := RowQuadrance P e f o
      Partners K (Entries G) e f o ∧ WholeComparison K ∧ CentreRoots K ∧
      ReturnsAt K e f o ∧ Readings.Periodic P e f ∧
      (∃ x, x≠o ∧ Readings.Reading A x x ∧ Readings.Reading A o o ∧
        (∃ t, Plus P e f e e t ∧ Times P e f x x t) ∧ ¬ Compares P e o x) ∧
      ¬ (UnitStreams P e ∧ Columns P e f A) ∧ ¬ Conditions K e f o ∧
      (∀ d : DualTests P e f o, let p := d.1.geometry.spine
        ∀ i, ¬ Basis.Full (FlagPlane P e f) (east p) (north p) i)) ∧
    VerifiedBit constructedTable (
      (∃ (X : Type) (K : X → X → X → Prop) (e f o : X), Conditions K e f o) ↔
      ∃ (Y : Type) (T : Y → Y → Y → Prop), Flow.ClosedTable T ∧ WholeComparison T) :=
  ⟨verify_proof _ contact_boundary,verify_proof _ ContactsTest.existence_iff⟩

#print axioms contact_boundary
#print axioms recorded_contact_boundary
end Concise.FieldModel
