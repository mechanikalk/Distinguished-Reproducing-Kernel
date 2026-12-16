import GrowthLift
import GrowthMotions
import GrowthSelection

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PhaseGrowth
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

/-- No symmetry of either point is lost or gained in matching the
    diagonal labels. Only symmetries of the compact table are tested. -/
theorem equal_stabilizers (F : Type) [Fld F] :
    StableReturn (compactPoint (F:=F)) negPoint ↔
      ∀ x : Pt F, ∃ y, negPoint y y = compactPoint x x ∧
        ∀ g, Preserves compactPoint g → (g x=x ↔ g y=y) := by
  constructor
  · intro st x
    obtain ⟨a,_,c,_,fa,_,fc,_,sq,_,ac,_⟩ := coefficients st x
    refine ⟨sm c x,(scale_diagonal x fc).mpr ?_,?_⟩
    · have q : c*c*(𝟙+h x x)=𝟙 := by
        rw [← sq]
        exact Eq.trans (by fring : c*c*(a*a)=(a*c)*(a*c)) (by rw [ac,mul1])
      rw [q]
    have back : sm a (sm c x) = x := by
      have step (u : F) : a*(c*u) = u := by rw [← mulA,ac,one_mul]
      exact pair_eq (step _) (step _)
    have reverse : StableAt compactPoint negPoint (sm c x) x := by
      exact ray_iff.mpr ⟨a,fa,back.symm⟩
    exact fun g p => ⟨(one_table _ _).mpr (fixed_scale fc x) g p,(one_table _ _).mpr reverse g p⟩
  intro lift x
  obtain ⟨y,hit,eq⟩ := lift x
  exact ⟨y,hit,(one_table _ _).mp (fun g p => (eq g p).mp)⟩

/-- Both tests on the right use only the function K : X → X → X. -/
theorem table_selection (F : Type) [Fld F] :
    ComplexOverFixed F ↔ DiagonalLift (compactPoint (F:=F)) ∧
      ∃ x y : Pt F, compactPoint x y ≠ compactPoint y x :=
  (PhaseGrowth.asymmetric_iff F).trans (and_congr (lift_iff F).symm Iff.rfl)

theorem boost_selection (F : Type) [Fld F] :
    ComplexOverFixed F ↔ Boosts F ∧ Reproducing F :=
  (complex_iff F).trans (and_congr (boosts_iff F).symm Iff.rfl)

theorem joint_cycle (lift : DiagonalLift (compactPoint (F:=F)))
    (asym : ∃ x y : Pt F, compactPoint x y ≠ compactPoint y x) :
    FourRule F ∧ (∃ d : Pt F → Pt F, CycleForms.Compatible d) ∧
    (∃ u v, Cycle.OrthogonalOutputs (Entries (compactPoint (F:=F))) u v) ∧
    PhaseDatum (Entries (compactPoint (F:=F))) pe pf po ∧
    ∃ A : (Pt F → F) → F, Design.Positive A ∧ Design.AverageLaw compactPoint A ∧
      ∀ x y, A (fun w => kk x (up w) * kk (up w) y) = kk x y := by
  obtain ⟨st,rep⟩ := (complex_iff F).mp ((table_selection F).mpr ⟨lift,asym⟩)
  have h := four_of_return st rep
  exact ⟨h,(four_products_iff F).mp h,(four_table F).mp h,(four_datum F).mp h,four_average h⟩

#print axioms equal_stabilizers
#print axioms table_selection
#print axioms boost_selection
#print axioms joint_cycle
end Concise.FieldModel.PhaseGrowth
