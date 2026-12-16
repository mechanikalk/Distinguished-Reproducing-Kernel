import SixTwist
import SixWeights
import SixMove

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
open Temperature Release
open ClaudeModel.CycleForms
variable {F : Type} [Fld F]

open ClaudeModel.SixPhase

/-- A single table with the actual signed partners, positive reproduction
    at every homogeneous pair, and no normalized mixed operator. -/
def Separation (F : Type) [Fld F] :=
  let K := Entries (compactPoint (F:=F))
  let M := Entries (fun x y : Pt F => (chartInv (kkMinus (up x) (up y)),𝟘))
  WholeComparison K ∧ ReturnsAt K pe pf po ∧ Partners K M pe pf po ∧
  (∀ c : F, c*c ≠ -𝟙) ∧
  (∃ A : (Pt F → F) → F, Design.Positive A ∧ Design.AverageLaw compactPoint A ∧
      ∀ x y, A (fun w => kk x (up w) * kk (up w) y) = kk x y) ∧
  (∃ d : Pt F → Pt F, d pe ≠ po ∧
    ∀ v w x, compact (d v) (boost w x) = boost v (compact (d w) x)) ∧
  (∀ v w : Pt F, ∀ x, compact v (compact w x) = act (-𝟙) (boost v (boost w x))) ∧
  (¬ ∃ d : Pt F → Pt F, CycleForms.Compatible d) ∧
  (¬ ∃ J : P3 F → P3 F, (∀ v x, J (boost v x) = boost v (J x)) ∧
      (∀ x, J (J x) = act (-𝟙) x)) ∧
  (¬ ∃ u v, Cycle.OrthogonalOutputs K u v) ∧ ¬ CentreRoots K ∧
  (¬ ∃ e f o, PhaseDatum K e f o) ∧ ¬ Repeat.Reports K pe po

theorem separated {z r s : F} (no : ∀ c : F, c*c ≠ -𝟙)
    (unit : z*z† = 𝟙) (mass : r*r† + (s*s† + s*s†) = two)
    (cancel : r*r† + s*s†*(z*z + z†*z†) = 𝟘) : Separation F := by
  let K := Entries (compactPoint (F:=F))
  have frame := (ReflectionExamples.model_frame F).1
  have whole := comparison_one.mpr ⟨_,_,_,frame⟩
  have pos := SixPhase.positive z r s
  have rep := SixPhase.table unit mass cancel
  have fail : ¬ CentreRoots K := by
    intro roots
    obtain ⟨i,sq,_⟩ := (RankTest.model_centre F).mp roots
    exact no i sq
  have test : ¬ ∃ u v, Cycle.OrthogonalOutputs K u v :=
    fun h => fail ((Cycle.roots frame).mp h)
  have bad : ¬ ∃ d : Pt F → Pt F, CycleForms.Compatible d :=
    fun h => test ((product_test F).mp h)
  refine ⟨whole,frame,?_,no,⟨_,pos,rep,SixPhase.reproduce unit mass cancel⟩,
    average_shift pos rep,same_direction_pair,bad,fun h => test ((central_test F).mp h),
    test,fail,fun h => test (Cycle.joint.mpr h).2,fun h => bad (product_reports h)⟩
  have d := model_tests F
  have g : Reconstructs (Q : Pt F → Pt F → Prop) pe pf po K :=
    direct_dual.mpr ⟨dual_tests_start.mp d,fun x y z => (compact_graph F x y z).symm⟩
  obtain ⟨eq,k,_⟩ := g.both
  have datum : Datum K pe pf po :=
    dual_tests_datum.mpr ⟨move_tests d eq,fun x y z => (k x y z).trans (eq.dual pe true x y z)⟩
  obtain ⟨p,anc,ab,val⟩ := datum_iff.mp datum
  exact partners_iff.mpr ⟨p,anc,ab,val,fun x y z =>
    (chart_negative F x y z).symm.trans (eq.dual pe false x y z)⟩

theorem six_counterexample : ∃ (F : Type) (_ : Fld F), Separation F := by
  obtain ⟨D,field,_,_,no,sq,fix,sk,jj⟩ := SixPhase.parameters
  obtain ⟨_,_,_,unit,mass,cancel⟩ := SixPhase.weights sq fix sk jj
  exact ⟨D,field,separated no unit mass cancel⟩

#print axioms Separation
#print axioms separated
#print axioms six_counterexample
end Concise.FieldModel
