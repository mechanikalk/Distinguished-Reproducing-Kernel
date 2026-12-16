import PathSelection
import PathBridge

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
open Driven
namespace Euclid


/- Even a function graph with every path and finite return does
   not gain persistence merely by recording proved propositions. -/
theorem failed_script :
    let G := compactPoint (F:=Complex)
    let K := Entries G
    let P := Links K
    Focus K pe po ∧ RawSwap K pe pf ∧ OrbitEquation K pe pf po ∧
    (∀ x a b c, Runs K x a b c) ∧
    (∃ U, Script P pe U ∧ (∀ k, Mark P pe k → Agree K (PrefixRedo K pe U k)) ∧
      (∀ A : Prop, VerifiedBit (Redo K pe U) A ↔ A) ∧
      ¬ ∃ x y, Links (Redo K pe U) x y) ∧
    ¬ ∃ e f o, Feedback K e f o := by
  intro G K P
  obtain ⟨h,s,r,t,⟨U,u,fin,all,none⟩,bad⟩ := no_frame
  exact ⟨h,s,r,from_tree t,⟨U,⟨u.1,u.2.1⟩,fin,all,none⟩,
    fun ⟨e,f,o,p⟩ => bad ⟨e,f,o,Driven.active (feedback_iff.mp p)⟩⟩

theorem recorded_persistence :
    let result := ∀ {X : Type} {e f o : X} (K : X → X → X → Prop),
      Feedback K e f o ↔ ReturnsAt K e f o ∧ Fibres.Meets (Links K) e f ∧
        ∀ U, Script (Links K) e U → Agree K (Redo K e U)
    VerifiedBit (Entries (compactPoint (F:=Complex))) result ∧
    VerifiedBit constructedTable result ∧
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T →
      (∃ R a b c, RealizesKernel R a b c T) → VerifiedBit T result := by
  intro result
  have h : result := @Driven.feedback_criterion
  exact ⟨((ReflectionExamples.model_frame Complex).1.source.verified _).mpr h,
    verify_proof _ h, record_in_solutions _ h⟩

#print axioms failed_script
#print axioms recorded_persistence
end Euclid
end Concise.FieldModel
