import ModNative
import ModSpin
import ModUniform

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.Modulus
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
open PhaseGrowth
variable {i : Pt F}

/-- The three recovery obligations suffice on the model plane.
    No continuity witness or orientation of the returned table is supplied. -/
theorem model_closed (h : Three (Q (F:=F)) pe pf i) :
    Flow.ClosedTable (Entries (compactPoint (F:=F))) := by
  have full := model_full h
  obtain ⟨law,eq⟩ := ReflectionExamples.model_frame F
  exact Flow.close_of_dual (Basis.full_iff.mp full) true (exact_graph law eq)

theorem from_closure (closed : Flow.ClosedTable (Entries (compactPoint (F:=F)))) :
    ComplexOverFixed F := by
  have whole := comparison_one.mpr ⟨_,_,_,(ReflectionExamples.model_frame F).1⟩
  exact (cell_selection F).mpr (RootCell.original _ closed whole)

theorem three_selection (h : Three (Q (F:=F)) pe pf i) :
    ComplexOverFixed F := from_closure (model_closed h)

/-- The same law forces the angular average and every directed square
    root, as well as the existence of the finite paired motions. -/
theorem consequences (sel : ComplexOverFixed F) :
    let K := compactPoint (F:=F)
    SpinRoots K ∧ ConjugateReversals K ∧ Boosts F ∧
    FourRule F ∧ (∃ d : Pt F → Pt F, CycleForms.Compatible d) ∧
    (∃ u v, Cycle.OrthogonalOutputs (Entries K) u v) ∧
    PhaseDatum (Entries K) pe pf po ∧
    ∃ A : (Pt F → F) → F, Design.Positive A ∧ Design.AverageLaw K A ∧
      ∀ x y, A (fun w => kk x (up w) * kk (up w) y) = kk x y := by
  obtain ⟨lift,asym⟩ := (table_selection F).mp sel
  have half := (spin_selection F).mp sel
  exact ⟨half,(spin_conjugacy F).mp half,((boost_selection F).mp sel).1,joint_cycle lift asym⟩

#print axioms model_closed
#print axioms from_closure
#print axioms three_selection
#print axioms consequences
end Concise.FieldModel.Modulus
