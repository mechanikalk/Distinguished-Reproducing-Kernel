import JointDegreeShell

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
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
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)

/-- The shell and opposite-shift restrictions force every unit label to
    be the third doubling. No root or functional calculus is assumed. -/
theorem joint_degree_select (g : DiagonalClosed (Links K) K e f o)
    (balance : ∀ d, K e e d → ∃ a, Shell K e f e d a ∧ SquareValue (Links K) e f a ∧
      ∃ b, Plus (Links K) e f b a d ∧ NormBelow (Links K) e f a b)
    (opposite : ∀ x m, Plus (Links K) e f e m o → Plus (Links K) e f e x m → ¬ K x e e)
    (two : Plus (Links K) e f e e h) (sq : Times (Links K) e f h h c)
    (cu : Times (Links K) e f c h u) (cell : K e e d) : d=u := by
  obtain ⟨_,shell,sa,_,total,cap⟩ := balance d cell
  rcases joint_degree_shell_cases g two sq cu shell sa total cap with rfl|eq
  · have p := g.1.spine
    have op := Seed.moves p.incidence p.moves
    have re : Radial (Links K) e e := .inl rfl
    obtain ⟨m,neg⟩ := op.solve p.origin re (zero_axis p.origin)
    obtain ⟨x,shift⟩ := op.solve p.origin re ((op.vertical p.origin).mpr neg).axes.2.1
    exact (opposite x m neg shift (joint_degree_even g two sq cell neg shift)).elim
  exact eq

/-- An exact characterization among arbitrary input relations.
    Recognized expansion, first-shell balance, and distinction of
    the two opposite shifts are simultaneous requirements. -/
theorem joint_degree_iff :
    ReturnsAt K e f o ↔ DiagonalClosed (Links K) K e f o ∧
      (∀ d, K e e d → ∃ a, Shell K e f e d a ∧ SquareValue (Links K) e f a ∧
        ∃ b, Plus (Links K) e f b a d ∧ NormBelow (Links K) e f a b) ∧
      (∀ x m, Plus (Links K) e f e m o → Plus (Links K) e f e x m → ¬ K x e e) := by
  constructor
  · intro law
    exact ⟨law.source.diagonal,fun _ => joint_degree_shell law,
      fun _ _ => joint_degree_opposite law⟩
  rintro ⟨g,balance,opposite⟩
  have p := g.1.spine
  obtain ⟨h,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial (Links K) e e from .inl rfl) (.inl rfl)
  obtain ⟨c,sq⟩ := p.product two.1 two.1
  obtain ⟨u,cu⟩ := p.product (product_axis sq) two.1
  have all {d : X} := joint_degree_select (d:=d) g balance opposite two sq cu
  obtain ⟨_,_,_,hit,_⟩ := g.1.path
  have mul := p.incidence.projective_times p.moves
  exact (calibration_return_iff g (joint_degree_one p) two (p.unit_form two)).mpr
    ⟨⟨u,all hit ▸ hit,c,(mul _ _ _).mpr sq,(mul _ _ _).mpr cu⟩,
      fun _ _ l r => (all l).trans (all r).symm⟩

#print axioms joint_degree_select
#print axioms joint_degree_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
