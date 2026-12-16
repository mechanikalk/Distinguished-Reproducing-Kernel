import RepeatSelection
import RepeatBridge
import RepeatDecision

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

/- The second and third returns can agree merely because no script
   can be run. In this example both are the universal table. -/
theorem failed_repeat :
    let K := Entries (compactPoint (F:=Complex))
    let S := Common.Shared K pe
    let T := Common.Shared S pe
    Repeat.Reports K pe po ∧ LocalEdges K pe pf ∧ OrbitEquation K pe pf po ∧
    (∀ U, Script (Links K) pe U → ∀ k, Mark (Links K) pe k →
      Agree K (PrefixRedo K pe U k)) ∧
    (∀ x y z, S x y z ↔ x=po ∧ y=po ∧ z=pe) ∧
    (¬ ∃ j U, Script (Links S) j U) ∧
    (∀ x y z, T x y z) ∧ Agree T (Common.Shared T pe) ∧
    (∃ D, Corresponds D S S ∧ ¬ Corresponds D K K) ∧
    ¬ ∃ e f o, Repeat.Law K e f o := by
  intro K S T
  obtain ⟨h,t,g,finite,small,more,_⟩ := failed_common
  have b := Repeat.drop_stream h
  have r := Repeat.local_geometry b g t
  have no : ¬ Agree K S := fun eq =>
    r.spine.unit (((small _ _ _).mp ((eq po pe pe).mp (r.1.1 pe))).2.1.symm ▸ r.spine.origin)
  have stop : ¬ ∃ j U, Script (Links S) j U :=
    fun next => no ((Repeat.criterion K).mp ⟨b,t,g,next⟩).2.2
  have all : ∀ x y z, T x y z := fun _ _ _ _ s => (stop ⟨_,_,s⟩).elim
  refine ⟨b,t,g,finite,small,stop,all,
    (Repeat.stability_iff r b).mpr (fun nn => (nn no).elim),more,?_⟩
  rintro ⟨e,f,o,p⟩
  obtain ⟨s,_,ok⟩ := (Repeat.criterion K).mp p
  obtain ⟨_,rfl⟩ := r.source.chart_marks s.source
  exact no ok

theorem recorded_repeat :
    let result := ∀ {X : Type} {e f o : X} (K : X → X → X → Prop),
      Repeat.Law K e f o ↔ ReturnsAt K e f o ∧ Repeat.Reports K e o ∧ Agree K (Common.Shared K e)
    VerifiedBit (Entries (compactPoint (F:=Complex))) result ∧
    VerifiedBit constructedTable result ∧
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T result := by
  intro result
  have h : result := @Repeat.criterion
  exact ⟨((ReflectionExamples.model_frame Complex).1.source.verified _).mpr h,
    verify_proof _ h, record_in_solutions _ h⟩

#print axioms failed_repeat
#print axioms recorded_repeat
end Euclid
end Concise.FieldModel
