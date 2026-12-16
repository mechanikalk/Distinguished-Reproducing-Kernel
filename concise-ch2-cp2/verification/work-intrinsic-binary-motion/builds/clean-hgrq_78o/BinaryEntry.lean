import BinarySelection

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

/- Every nonzero axial point is observed with the same first image
   of the unit. Every meeting is unique if it exists. This example
   nevertheless refutes total convergence for that very image. -/
theorem failed_binary :
    let Q := Links (Entries (compactPoint (F:=Complex)))
    Start Q pe pf po ∧ ¬ Binary.Law Q pe pf po ∧
    ∃ D i y, Bridge Q Q D ∧ (∀ {a b}, D a b → Radial Q a b) ∧
      D pe i ∧ D i y ∧ Q pe y ∧
      (∀ x, Radial Q pe x → x≠po → ∃ U z, Printed Q pe i U ∧ FastGraph Q pe U ∧
        Intersects Q pe U z ∧ (z=x ∨ Q z x)) ∧
      (∀ U, Printed Q pe i U → FastGraph Q pe U → ∀ z w,
        Intersects Q pe U z → Intersects Q pe U w → w=z) ∧
      ¬ (∀ U, Printed Q pe i U → FastGraph Q pe U → ∃ z, Intersects Q pe U z) := by
  intro Q
  obtain ⟨b,t,g,_,_,_,_,_,_,no⟩ := failed_repeat
  have r := Repeat.local_geometry b g t
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have fail : ¬ Binary.Law Q pe pf po :=
    fun law => no ⟨_,_,_,(Binary.reports_iff r).mpr (Binary.analyse law).2⟩
  obtain ⟨_,⟨⟨i,j,s,edge,_⟩,_⟩⟩ := Repeat.has_script b
  have gi := (MotionTest.generator_edge d (x:=i)).mpr ⟨j,s,edge⟩
  have ph := (phase_image_iff p a).mpr (generator_phase p a (dilation_order p a d.2) gi)
  obtain ⟨D,y,k,ray,ei,iy,meet⟩ := (Binary.phase d.1).mpr ph
  refine ⟨dual_tests_start.mp d,fail,D,i,y,k,ray,ei,iy,meet,?_,?_,?_⟩
  · intro x rx nx
    obtain ⟨U,z,sc,hit,_,side⟩ := Binary.observe_axis r b x rx nx
    obtain ⟨pr,fast⟩ := (Binary.orient d gi).mp sc
    exact ⟨U,z,pr,fast,hit,side⟩
  · intro U pr fast _ _ hit
    exact (Repeat.script_hit r b ((Binary.orient d gi).mpr ⟨pr,fast⟩) hit).2 _
  intro all
  apply no
  refine ⟨pe,pf,po,(Repeat.criterion _).mpr ⟨r,b,(Repeat.fixed_hits r b).mpr ?_⟩⟩
  intro U sc
  obtain ⟨pr,fast⟩ := (Binary.orient d gi).mp sc
  exact all U pr fast

theorem recorded_binary :
    let result := ∀ {X : Type} {e f o : X} (Q : X → X → Prop),
      Binary.Law Q e f o ↔ ∃ K, Equivalent Q (Links K) ∧ Repeat.Law K e f o
    VerifiedBit (Entries (compactPoint (F:=Complex))) result ∧
    VerifiedBit constructedTable result ∧
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T result := by
  intro result
  have h : result := @Binary.criterion
  exact ⟨((ReflectionExamples.model_frame Complex).1.source.verified _).mpr h,
    verify_proof _ h, record_in_solutions _ h⟩

#print axioms failed_binary
#print axioms recorded_binary
end Euclid
end Concise.FieldModel
