import JointDegreeLadder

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

theorem joint_degree_one (p : Spine Q e f o) : SuccessorPoint Q e e := by
  have op := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  exact ⟨o,Projective.Mark.zero p.origin,(p.incidence.projective_plus p.moves _ _ _).mpr
    (op.commute p.origin (op.plus_zero re p.origin))⟩

theorem joint_degree_square (p : Spine Q e f o) (two : Plus Q e f e e h)
    (sq : Times Q e f a a b) : Projective.exponent Q e a h b := by
  have op := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  have ra := (product_axes sq).1
  have step := (add _ _ _).mpr (op.commute p.origin
    (op.plus_zero (show Radial Q e e from .inl rfl) p.origin))
  have z : Projective.exponent Q e a o e := ⟨ra,.zero p.origin⟩
  have first := z.2.next step ((mul _ _ _).mpr (p.unit_left ra))
  exact ⟨ra,first.next ((add _ _ _).mpr two) ((mul _ _ _).mpr sq)⟩

theorem joint_degree_minus (p : Spine Q e f o) (neg : Plus Q e f e m o) :
    Times Q e f m m e ∧ m≠e := by
  have op := Seed.moves p.incidence p.moves
  have rm := ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  obtain ⟨_,mm⟩ := p.product rm rm
  have eq := op.cancel p.origin (p.left_dist neg (p.unit_right rm) mm
    (p.times_zero_right rm)) (op.commute p.origin neg)
  refine ⟨eq ▸ mm,?_⟩
  rintro rfl
  exact p.unit (anisotropic p (adjoint_unit p) (adjoint_unit p)
    (p.unit_left (.inl rfl)) (p.unit_left (.inl rfl)) neg p.origin).1

/-- A square contribution anywhere in a diagonally closed table
    makes the opposite shift reproduce the unit in the unit column. -/
theorem joint_degree_even (g : DiagonalClosed Q K e f o)
    (two : Plus Q e f e e h) (sq : Times Q e f h h c) (cell : K e e c)
    (neg : Plus Q e f e m o) (shift : Plus Q e f e x m) : K x e e := by
  have p := g.1.spine
  have a := g.1.contact
  have idx := second_point p two
  have inK := (g.member idx).mp ⟨idx,c,(degree_diagonal p a g.order two idx c).mpr
    (joint_degree_square p two sq),cell⟩
  have mm := (joint_degree_minus p neg).1
  exact inK x e e ((shift_column p a shift).mpr
    (((shear_arithmetic p a g.order).powers _ _ _).mpr (joint_degree_square p two mm)))

/-- The two opposite shifts of an exact return have different labels. -/
theorem joint_degree_opposite (law : ReturnsAt K e f o)
    (neg : Plus (Links K) e f e m o) (shift : Plus (Links K) e f e x m) : ¬ K x e e := by
  obtain ⟨p,_,_,ag⟩ := geometry law
  obtain ⟨mm,ne⟩ := joint_degree_minus p neg
  intro cell
  obtain ⟨y,form,t,sq,cu⟩ := (ag x e e).mp cell
  obtain ⟨_,_,_,only⟩ := form_value p true x e
  obtain rfl := (only _ form).trans (only _ (p.unit_form shift)).symm
  have mul := p.incidence.projective_times p.moves
  obtain rfl := p.incidence.rays.single ((mul _ _ _).mp sq) mm
  exact ne (p.incidence.rays.single (p.unit_left (product_axes mm).1) ((mul _ _ _).mp cu))

#print axioms joint_degree_one
#print axioms joint_degree_square
#print axioms joint_degree_minus
#print axioms joint_degree_even
#print axioms joint_degree_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
