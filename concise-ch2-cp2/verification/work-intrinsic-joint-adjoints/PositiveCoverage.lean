import PositiveJoint

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn PolarCode Ordered
open NativeIncidencePlane (Power)

/-- Translate a comparison to the origin. The two directions
    test whether the gap or its opposite is a represented norm. -/
theorem positive_coverage_gap (p : Spine Q e f o) (gap : Plus Q e f x a y) :
    (NormBelow Q e f x y ∨ NormBelow Q e f y x) ↔
    SquareValue Q e f a ∨ ∃ b, Plus Q e f a b o ∧ SquareValue Q e f b := by
  have op := Seed.moves p.incidence p.moves
  have axes := (p.incidence.projective_plus p.moves _ _ _).mpr gap
  have base := op.plus_zero axes.1 p.origin
  refine (or_congr (norm_add_iff p base gap) (norm_add_iff p gap base)).trans ?_
  constructor
  · rintro (⟨_,sb,add⟩|⟨_,sb,add⟩)
    · have rb := (norm_square_fixed p sb).1
      exact .inl (op.single p.origin (op.commute p.origin (op.plus_zero rb p.origin)) add ▸ sb)
    exact .inr ⟨_,add,sb⟩
  rintro (sa|⟨_,add,sb⟩)
  · exact .inl ⟨_,sa,op.commute p.origin (op.plus_zero axes.2.1 p.origin)⟩
  exact .inr ⟨_,sb,add⟩

/-- Every fixed label is a difference of two norms, and every
    difference of two norms is fixed. -/
theorem positive_coverage_signs (p : Spine Q e f o) :
    NormComparison Q e f ↔
    ∀ a, Adjoint Q e f a a → SquareValue Q e f a ∨
      ∃ b, Plus Q e f a b o ∧ SquareValue Q e f b := by
  constructor
  · intro compare a fixed
    obtain ⟨x,y,sx,sy,gap⟩ := norm_difference p fixed
    exact (positive_coverage_gap p gap).mp (compare x y sx sy)
  intro signs x y sx sy
  have fx := norm_square_fixed p sx
  have fy := norm_square_fixed p sy
  obtain ⟨a,gap⟩ := (Seed.moves p.incidence p.moves).solve p.origin fx.1 fy.1
  exact (positive_coverage_gap p gap).mpr (signs a (norm_fixed_gap p fx fy gap))

theorem positive_coverage_iff (r : ReturnsAt K e f o) :
    positive_joint K ↔ (∃ x, ordered_grows K x) ∧ UnitCoverage (Links K) := by
  obtain ⟨p,anc,comm,_⟩ := geometry r
  exact (positive_selection r).trans (and_congr Iff.rfl
    ((unit_coverage_iff p anc comm).trans (positive_coverage_signs p)).symm)

#print axioms positive_coverage_gap
#print axioms positive_coverage_signs
#print axioms positive_coverage_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
