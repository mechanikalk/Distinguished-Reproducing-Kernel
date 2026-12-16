import SurvivalSelection
import SurvivalOrigin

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
open Survival
namespace Euclid

/- Nonempty persistent output and a paired symmetry at every finite
   cutoff can coexist with precisely one surviving triple. -/
theorem singleton :
    let G := compactPoint (F:=Complex)
    let K := Entries G
    let P := Links K
    Separation ∧ Coupled K ∧
    ∃ U, RankTest.Readout G pe po U ∧
      (∀ k, Mark P pe k → Agree K (PrefixRedo K pe U k) ∧ Coupled (PrefixRedo K pe U k)) ∧
      (∀ x y z, Redo K pe U x y z ↔ x=po ∧ y=po ∧ z=pe) ∧
      ¬ Coupled (Redo K pe U) := by
  intro G K P
  have s := copies_without_centres
  obtain ⟨t,cp⟩ := s.2.1
  have r := (ReflectionExamples.model_frame Complex).1
  obtain ⟨U,read,finite,cell,only⟩ := origin_survives
  have run := (trace_iff r.source.diagonal.tests).mp ((readout_iff G r).mp read)
  have miss := (null_test r run).mpr only
  have pin := (singleton_iff G r cp read).mp miss
  refine ⟨s,coupled G r (fun _ _ _ => Iff.rfl),U,read,
    fun k mk => ⟨finite k mk,coupled G r (finite k mk)⟩,?_,
    fun h => miss (forces_meeting r h)⟩
  intro x y z
  refine ⟨pin x y z,?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact cell

theorem recorded_survival :
    let result := (∃ (X : Type) (F : X → X → X) (e f o : X), LocalReturn F e f o ∧
      (∃ t, Copies F e o t) ∧ ∀ U, RankTest.Readout F e o U → Coupled (Redo (Entries F) e U)) ↔
      ∃ (Y : Type) (G : Y → Y → Y), Flow.ClosedTable (Entries G) ∧ WholeComparison (Entries G)
    VerifiedBit (Entries (compactPoint (F:=Complex))) result ∧
    VerifiedBit constructedTable result ∧
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T result :=
  ⟨((ReflectionExamples.model_frame Complex).1.source.verified _).mpr Survival.existence,
    verify_proof _ Survival.existence, record_in_solutions _ Survival.existence⟩

#print axioms singleton
#print axioms recorded_survival
end Euclid
end Concise.FieldModel
