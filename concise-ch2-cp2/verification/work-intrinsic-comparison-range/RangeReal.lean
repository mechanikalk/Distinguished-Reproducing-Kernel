import HistoryModel
import RangeUniform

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

theorem Euclid.line_mark_bound :
    let P := Links (Entries (compactPoint (F:=Euclid.Line)))
    ∀ x, SquareValue P pe pf x → ∃ n, Mark P pe n ∧ NormBelow P pe pf x n := by
  intro P x sx
  have d := model_tests Euclid.Line
  have eq := (ReflectionExamples.model_frame Euclid.Line).2
  have p := (move_tests d eq).1.geometry.spine
  have marks (n : Nat) : Mark P pe (Euclid.num n,𝟘) := by
    induction n with
    | zero => exact .zero p.origin
    | succ n ih =>
      exact ih.step ((p.incidence.projective_plus p.moves _ _ _).mpr
        ((gap_plus d eq _ _ _).mp (model_plus (Euclid.num n) 𝟙)))
  have rx := (norm_square_fixed p sx).1
  obtain ⟨u,rfl⟩ := (model_axis_iff x).mp ((eq.radial _ _).mpr rx)
  obtain ⟨n,t,slack⟩ := Euclid.bounded u
  have star := (gap_adjoint d eq _ _).mp (model_adjoint t)
  have add := (gap_plus d eq _ _ _).mp (model_plus u (t*t))
  have value : u + t*t = Euclid.num n := by
    rw [slack,add_left_comm,addN,add0]
  rw [value] at add
  exact ⟨_,marks n,_,⟨_,_,star,(gap_times d eq _ _ _).mp (model_times t t)⟩,add⟩

/-- The same real line used to construct the complex witness already
    satisfies radial uniqueness but cannot support the phase test. -/
theorem real_unique :
    let K := Entries (compactPoint (F:=Euclid.Line))
    WholeComparison K ∧ Range.Unique K ∧ ¬ matched (ReflectionExamples.modelStage Euclid.Line) := by
  intro K
  obtain ⟨law,_,whole,_⟩ := growing_pair Euclid.Line
  refine ⟨whole,(Range.unique_bound law).mpr Euclid.line_mark_bound,?_⟩
  intro h
  have frame := ReflectionExamples.model_frame Euclid.Line
  have phase := move_phase_tests (matching_phase frame.1.source.diagonal.tests h) frame.2.reverse
  obtain ⟨c,sq,_⟩ := (phase_test_iff Euclid.Line).mp phase
  exact Cplx.real_no_i Euclid.stable c sq

#print axioms Euclid.line_mark_bound
#print axioms real_unique
end Concise.FieldModel
