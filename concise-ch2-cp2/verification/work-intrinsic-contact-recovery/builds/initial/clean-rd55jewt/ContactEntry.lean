import ContactDecision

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
namespace Euclid

open NativeIncidenceDiagram.LocalBook.Profile.Flow

/- The constructive countable example is proper and passes all
   the geometric tests. Its coverage and endpoint uniqueness
   still do not give total convergence. -/
theorem failed_contact :
    let Q := Links (Entries (compactPoint (F:=Complex)))
    (¬ ∀ x y, Q x y) ∧ Start Q pe pf po ∧ ¬ Contact.Test Q pe pf ∧
    ∃ D i y, Bridge Q Q D ∧ (∀ {a b}, D a b → Radial Q a b) ∧
      D pe i ∧ D i y ∧ Q pe y ∧
      (∀ x, Radial Q pe x → ¬ Origin Q x → ∃ U z, Printed Q pe i U ∧ FastGraph Q pe U ∧
        Intersects Q pe U z ∧ (z=x ∨ Q z x)) ∧
      (∀ U, Printed Q pe i U → FastGraph Q pe U → ∀ z w,
        Intersects Q pe U z → Intersects Q pe U w → w=z) ∧
      ¬ (∀ U, Printed Q pe i U → FastGraph Q pe U → ∃ z, Intersects Q pe U z) := by
  intro Q
  obtain ⟨h,no,D,i,y,d,ray,ei,iy,edge,read,one,miss⟩ := failed_binary
  have p := h.1.spine
  have proper : ¬ ∀ x y, Q x y := fun all => p.origin po (all po po)
  refine ⟨proper,h,?_,D,i,y,d,ray,ei,iy,edge,
    fun x rx nx => read x rx (fun eq => nx (eq.symm ▸ p.origin)),one,miss⟩
  intro passes
  obtain ⟨o,q⟩ := Contact.recover passes proper
  have eq := p.pin q.1.1
  exact no (eq ▸ q)

theorem recorded_contact :
    let result := ∀ {X : Type} {e f : X} (Q : X → X → Prop),
      Contact.Test Q e f ∧ (¬ ∀ x y, Q x y) ↔
        ∃ o K, Equivalent Q (Links K) ∧ Repeat.Law K e f o
    VerifiedBit (Entries (compactPoint (F:=Complex))) result ∧
    VerifiedBit constructedTable result ∧
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T result := by
  intro result
  have h : result := @Contact.criterion
  exact ⟨((ReflectionExamples.model_frame Complex).1.source.verified _).mpr h,
    verify_proof _ h, record_in_solutions _ h⟩

#print axioms failed_contact
#print axioms recorded_contact
end Euclid
end Concise.FieldModel
