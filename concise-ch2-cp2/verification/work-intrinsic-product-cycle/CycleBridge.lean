import CycleReturn
import CycleTest
import CycleScalar
import CycleLoop
import CycleReflection
import CycleRotation
import DesignBridge
import RankTwist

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

/-- The existence of a change of direction compatible with all products
    and entries is exactly an incidence test on two reversed outputs. -/
theorem product_test (F : Type) [Fld F] :
    (∃ d : Pt F → Pt F, CycleForms.Compatible d) ↔
      ∃ u v, Cycle.OrthogonalOutputs (Entries (compactPoint (F:=F))) u v := by
  refine Iff.trans ?_ ((Cycle.roots (ReflectionExamples.model_frame F).1).trans
    (RankTest.model_centre F)).symm
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨a,sq,sk,_⟩ := (exact_iff d).mp h
    exact ⟨a,sq,sk⟩
  rintro ⟨a,sq,sk⟩
  exact ⟨sm a,(exact_iff _).mpr ⟨a,sq,sk,fun _ => rfl⟩⟩

theorem product_phase (F : Type) [Fld F] :
    (∃ d : Pt F → Pt F, CycleForms.Compatible d) ↔
      PhaseDatum (Entries (compactPoint (F:=F))) pe pf po := by
  have r := (ReflectionExamples.model_frame F).1
  exact (product_test F).trans ((Cycle.roots r).trans (roots_phase_datum r))

/-- A known supplier from the earlier reproduced-motion rules. -/
theorem product_reports (p : Repeat.Reports (Entries (compactPoint (F:=F))) pe po) :
    ∃ d : Pt F → Pt F, CycleForms.Compatible d := by
  have r := (ReflectionExamples.model_frame F).1
  exact (product_test F).mpr ((Cycle.roots r).mpr (Repeat.roots r p))

theorem product_average (d : Pt F → Pt F) (good : CycleForms.Compatible d) :
    ∃ A : (Pt F → F) → F, Design.Positive A ∧ Design.AverageLaw compactPoint A ∧
      ∀ u v, A (fun z => kk u (up z) * kk (up z) v) = kk u v := by
  obtain ⟨a,sq,sk,_⟩ := (exact_iff d).mp good
  exact ⟨_,(Design.positive_table sq sk).1,(Design.positive_table sq sk).2,Design.reproduce sq sk⟩

theorem moved_shift (m : ∃ a : F, a† ≠ a) :
    ∃ d : Pt F → Pt F, d pe ≠ po ∧
      ∀ v w x, compact (d v) (boost w x) = boost v (compact (d w) x) := by
  obtain ⟨a,ne⟩ := m
  let b := a + -a†
  have sk : b† = -b := by
    unfold b
    rw [cjA,cjN,cjJ,neg_add_distrib,neg_neg,addC]
  refine ⟨sm b,?_,shift sk⟩
  intro z
  have eq : b*𝟙 = 𝟘 := congrArg Prod.fst z
  rw [mul1] at eq
  exact ne (neg_inj (neg_unique eq))

theorem average_shift {A : (Pt F → F) → F} (pos : Design.Positive A)
    (rep : Design.AverageLaw compactPoint A) :
    ∃ d : Pt F → Pt F, d pe ≠ po ∧
      ∀ v w x, compact (d v) (boost w x) = boost v (compact (d w) x) :=
  moved_shift (Design.moved_scalar (Design.on_projective pos) ((Design.chart_iff pos).mp rep))

/-- Positive reproduction already supplies a skew plane. The remaining
    normalization test is whether its weight has a fixed square root. -/
theorem normalizing_weight {A : (Pt F → F) → F} (pos : Design.Positive A)
    (rep : Design.AverageLaw compactPoint A) :
    let P := Links (Entries (compactPoint (F:=F)))
    ∃ i w, RankTest.PlaneAt P pe pf po i w ∧
      ((∃ d : Pt F → Pt F, CycleForms.Compatible d) ↔
        ∃ b, Adjoint P pe pf b b ∧ Times P pe pf b b w) := by
  intro P
  obtain ⟨i,w,pl⟩ := (Design.forced_asymmetry pos rep).2
  have r := (ReflectionExamples.model_frame F).1
  exact ⟨i,w,pl,(product_test F).trans ((Cycle.roots r).trans
    ((RankTest.centre_loop _ r).trans (RankTest.square_iff _ r pl)))⟩

/-- A nonzero mixed-product map alone does not suffice. This example
    makes no claim about the existence of a positive reproducing sum. -/
theorem unnormalized :
    ∃ (D : Type) (_ : Fld D), WholeComparison (Entries (compactPoint (F:=D))) ∧
      (∃ d : Pt D → Pt D, d pe ≠ po ∧
        ∀ v w x, compact (d v) (boost w x) = boost v (compact (d w) x)) ∧
      ¬ ∃ d : Pt D → Pt D, CycleForms.Compatible d := by
  obtain ⟨D,inst,m,no⟩ := Twist.exists_twist
  refine ⟨D,inst,comparison_one.mpr ⟨_,_,_,(ReflectionExamples.model_frame D).1⟩,moved_shift m,?_⟩
  rintro ⟨d,t⟩
  obtain ⟨a,sq,_⟩ := (exact_iff d).mp t
  exact no a sq

#print axioms product_test
#print axioms product_phase
#print axioms product_reports
#print axioms product_average
#print axioms moved_shift
#print axioms average_shift
#print axioms normalizing_weight
#print axioms unnormalized
end Concise.FieldModel
