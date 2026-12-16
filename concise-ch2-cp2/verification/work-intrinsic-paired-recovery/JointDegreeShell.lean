import JointDegreeOpposite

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

/-- In the shell formula at the unit, the complementary term is
    the square of the shifted unit. It is independent of the label. -/
theorem joint_degree_complement (p : Spine (Links K) e f o)
    (two : Plus (Links K) e f e e h) (sq : Times (Links K) e f h h c)
    (s : Shell K e f e d a) : Plus (Links K) e f c a d := by
  obtain ⟨_,_,_,form,bb,total⟩ := s
  obtain ⟨_,_,_,single⟩ := form_value p true e e
  obtain rfl := (single _ form).trans (single _ (p.unit_form two)).symm
  exact p.incidence.rays.single bb sq ▸ total

/-- Exact return supplies a nonnegative shell at the unit.
    The shell is at most its complement, with equality here. -/
theorem joint_degree_shell (law : ReturnsAt K e f o) (cell : K e e d) :
    ∃ a, Shell K e f e d a ∧ SquareValue (Links K) e f a ∧
      ∃ b, Plus (Links K) e f b a d ∧ NormBelow (Links K) e f a b := by
  obtain ⟨p,anc,_,_⟩ := geometry law
  obtain ⟨h,c,u,two,four,eight,_,hit,_⟩ := Temperature.first law
  obtain rfl := datum_functional law.datum e e d u cell hit
  obtain ⟨_,sq⟩ := p.product two.1 two.1
  have hh := p.left_dist two (p.unit_right two.1) (p.unit_right two.1) sq
  obtain rfl := p.incidence.single p.moves hh four
  have sh := square_sum p anc (unit_square p) (unit_square p) two
  exact ⟨_,⟨cell,_,_,p.unit_form two,sq,eight⟩,square_sum p anc sh sh four,
    _,eight,norm_refl p four.1⟩

/-- The shell test alone allows the second or third doubling.
    No single-valuedness of the unit cell is assumed. -/
theorem joint_degree_shell_cases (g : DiagonalClosed (Links K) K e f o)
    (two : Plus (Links K) e f e e h) (sq : Times (Links K) e f h h c)
    (cu : Times (Links K) e f c h u)
    (s : Shell K e f e d a) (sa : SquareValue (Links K) e f a)
    (total : Plus (Links K) e f b a d) (cap : NormBelow (Links K) e f a b) : d=c ∨ d=u := by
  have p := g.1.spine
  have op := Seed.moves p.incidence p.moves
  have ca := joint_degree_complement p two sq s
  obtain rfl := op.cancel p.origin (op.commute p.origin total) (op.commute p.origin ca)
  have four := p.left_dist two (p.unit_right two.1) (p.unit_right two.1) sq
  have eight := p.left_dist two (p.unit_right four.1) (p.unit_right four.1) cu
  obtain ⟨_,mj,diag,_⟩ := g.degree_at s.1
  have pow := (degree_diagonal p g.1.contact g.order two mj d).mp diag
  exact joint_degree_interval p g.1.contact two four eight pow
    ⟨a,sa,ca⟩ ((norm_add_iff p ca eight).mpr cap)

#print axioms joint_degree_complement
#print axioms joint_degree_shell
#print axioms joint_degree_shell_cases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
