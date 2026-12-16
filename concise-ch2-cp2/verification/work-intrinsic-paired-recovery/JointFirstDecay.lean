import JointZeroShell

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

/-- In the linear table d = 1 + N(x). The shell is the opposite
    of the represented product d·N(x), including when x is zero. -/
theorem joint_first_shell (g : DiagonalClosed (Links K) K e f o)
    (ag : Agree K (AtIndex (Links K) e f o e))
    (s : Shell K e f x d a) :
    SquareValue (Links K) e f d ∧ ¬ Origin (Links K) d ∧
    ∃ b, SquareValue (Links K) e f b ∧ Plus (Links K) e f a b o := by
  have p := g.1.spine
  have anc := g.1.contact
  have op := Seed.moves p.incidence p.moves
  obtain ⟨cell,h,c,form,sq,total⟩ := s
  have rh := (product_axes sq).1
  have step := (p.incidence.projective_plus p.moves _ _ _).mpr
    (op.commute p.origin (op.plus_zero (show Radial (Links K) e e from .inl rfl) p.origin))
  have base : Projective.exponent (Links K) e h o e := ⟨rh,.zero p.origin⟩
  have pow : Projective.exponent (Links K) e h e h :=
    ⟨rh,base.2.next step ((p.incidence.projective_times p.moves _ _ _).mpr (p.unit_left rh))⟩
  have hit : AtIndex (Links K) e f o e x x h :=
    ⟨h,(row_factor p anc x x h).mpr form,
      ((shear_arithmetic p anc g.order).powers _ _ _).mpr pow⟩
  have single := (at_index g.tests (joint_degree_one p)).power_single
  obtain rfl := single _ _ _ _ ((ag x x d).mp cell) hit
  have nd := compact_live p anc form
  obtain ⟨n,pair,inc⟩ := form
  have plus := (p.incidence.projective_plus p.moves _ _ _).mp inc
  have sn := diagonal_square p anc pair
  have sd := square_sum p anc (unit_square p) sn plus
  obtain ⟨b,dn⟩ := p.product rh pair.1
  have db := p.left_dist plus (p.unit_right rh) dn sq
  obtain ⟨_,ba⟩ := op.sum_exists p.origin (product_axis dn)
    ((p.incidence.projective_plus p.moves _ _ _).mpr total).2.1
  have zero := op.cancel p.origin (add_chain p db ba total) (op.plus_zero rh p.origin)
  exact ⟨sd,nd,b,square_product p (unit_central g.order) sd sn dn,
    op.commute p.origin (zero ▸ ba)⟩

/-- Every marked multiple of the linear shell is strictly below
    the diagonal. The test holds from the initial frontier. -/
theorem joint_linear_decay (g : DiagonalClosed (Links K) K e f o)
    (ag : Agree K (AtIndex (Links K) e f o e)) : Temperature.Decays K e f 1 1 := by
  have p := g.1.spine
  have anc := g.1.contact
  have op := Seed.moves p.incidence p.moves
  intro m mark
  refine ⟨0,?_⟩
  intro i _ x _ d a z v u shell mz zv du
  rw [joint_first_power p zv,joint_first_power p du]
  obtain ⟨sd,nd,b,sb,ab⟩ := joint_first_shell g ag shell
  obtain ⟨t,mb⟩ := p.product mark.radial (norm_square_fixed p sb).1
  have st := square_product p (unit_central g.order) (Growth.nonnegative p anc mark) sb mb
  have opp := p.left_dist ab mz mb (p.times_zero_right mark.radial)
  have rd := (norm_square_fixed p sd).1
  obtain ⟨_,td⟩ := op.sum_exists p.origin (product_axis mb) rd
  have sum := add_chain p opp td (op.commute p.origin (op.plus_zero rd p.origin))
  have live := norm_sum_live p sd st nd (op.commute p.origin td)
  exact ⟨(norm_test p anc _ _).mpr ⟨_,square_sum p anc st sd td,sum⟩,
    (norm_strict p sum).mpr live⟩

#print axioms joint_first_shell
#print axioms joint_linear_decay
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
