import ReadingObstruction
import ReadingGap
import ReadingSelection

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
open Readings

theorem reading_boundary :
    ∃ (X : Type) (F G : X → X → X) (e f o : X),
      let K := Entries F
      let P := Links K
      let A := RowQuadrance P e f o
      Partners K (Entries G) e f o ∧ WholeComparison K ∧ CentreRoots K ∧
      ReturnsAt K e f o ∧ Periodic P e f ∧
      (∃ x, x≠o ∧ Reading A x x ∧ Reading A o o ∧
        (∃ t, Plus P e f e e t ∧ Times P e f x x t) ∧ ¬ Compares P e o x ∧
        ∀ s t, Continuity.SignedRatio P e s → Flow.Positive P e t →
          Flow.Ball P e s x t → Flow.Ball P e s o t) ∧
      ¬ Comparable P e A ∧ ¬ Distinguishes P e A ∧ ¬ (Recurrent P e A ∧ Contacts P e A) ∧
      ¬ Selected K ∧ ¬ Flow.ClosedTable K := by
  let K := Entries (compactPoint (F:=Extension))
  let P := Links K
  let A := RowQuadrance P pe pf po
  obtain ⟨_,w,roots,r,twin,_,_,nc⟩ := function_gap
  have d := r.source.diagonal.tests
  have rows : RowGraph P pe pf po A := .inl fun _ _ _ => Iff.rfl
  have phase := (centre_roots_iff r.source).mp roots
  obtain ⟨_,_,gi⟩ := phase_tests_iff.mp phase
  have per := twin_periodic d.1.geometry r.source.diagonal.order gi twin
  obtain ⟨x,ax,ao,sq,no⟩ := function_unordered
  obtain ⟨ne,shadow,miss⟩ := origin_shadow d rows twin ax no
  refine ⟨Pt Extension,compactPoint,reciprocalPoint,pe,pf,po,function_partners,w,roots,r,per,
    ⟨x,ne,ax,ao,sq,no,shadow⟩,fun c => c po x ao ax no,miss,?_,
    fun a => nc ((Readings.selection _).mp a).1,nc⟩
  intro both
  have act := twin_still d.1.geometry r.source.diagonal.order rows gi twin
  obtain ⟨_,b⟩ := (readings_iff d rows).mp ⟨act,both⟩
  exact miss (full_distinguishes d rows b)

theorem recorded_reading_boundary :
    VerifiedBit constructedTable (∃ (X : Type) (F G : X → X → X) (e f o : X),
      let K := Entries F
      let P := Links K
      let A := RowQuadrance P e f o
      Partners K (Entries G) e f o ∧ WholeComparison K ∧ CentreRoots K ∧
      ReturnsAt K e f o ∧ Periodic P e f ∧
      (∃ x, x≠o ∧ Reading A x x ∧ Reading A o o ∧
        (∃ t, Plus P e f e e t ∧ Times P e f x x t) ∧ ¬ Compares P e o x ∧
        ∀ s t, Continuity.SignedRatio P e s → Flow.Positive P e t →
          Flow.Ball P e s x t → Flow.Ball P e s o t) ∧
      ¬ Comparable P e A ∧ ¬ Distinguishes P e A ∧ ¬ (Recurrent P e A ∧ Contacts P e A) ∧
      ¬ Selected K ∧ ¬ Flow.ClosedTable K) ∧
    VerifiedBit constructedTable (∀ (X : Type) (K : X → X → X → Prop),
      Selected K ↔ Flow.ClosedTable K ∧ WholeComparison K) :=
  ⟨verify_proof _ reading_boundary,verify_proof _ (fun _ => Readings.selection)⟩

#print axioms reading_boundary
#print axioms recorded_reading_boundary
end Concise.FieldModel
