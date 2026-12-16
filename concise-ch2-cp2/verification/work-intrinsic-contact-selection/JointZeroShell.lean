import JointDegreeModels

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
variable {e f o : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn PolarCode Ordered Positive ScriptSign
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

local notation "V" => (Rc × Rc)
local notation "W" => (Rc × Rc × Rc)
local notation "Z" => polar_code_zero
local notation "E" => polar_code_one (Links K) e
local notation "mul" => polar_code_mul
local notation "add" => polar_code_add
local notation "neg" => polar_code_neg
local notation "star" => polar_code_star

variable {c : Bool}

open Temperature
variable {h a b d x u y z m j t : X} {L : X → X → X → Prop}

/-- Every diagonal of the quadratic comparison has zero shell.
    The proof uses the actual comparison, including its own incidence. -/
theorem joint_empty_shell (g : DiagonalClosed (Links K) K e f o)
    (two : Plus (Links K) e f e e h)
    (ag : Agree K (AtIndex (Links K) e f o h))
    (s : Shell K e f x d a) :
    a=o ∧ SquareValue (Links K) e f d ∧ ¬ Origin (Links K) d := by
  have p := g.1.spine
  have anc := g.1.contact
  obtain ⟨cell,k,b,form,sq,total⟩ := s
  have prod := joint_degree_square p two sq
  have hit : AtIndex (Links K) e f o h x x b :=
    ⟨k,(row_factor p anc x x k).mpr form,
      ((shear_arithmetic p anc g.order).powers _ _ _).mpr prod⟩
  have single := (at_index g.tests (second_point p two)).power_single
  obtain rfl := single _ _ _ _ hit ((ag x x d).mp cell)
  have op := Seed.moves p.incidence p.moves
  have nz := compact_live p anc form
  obtain ⟨_,pair,inc⟩ := form
  have hs := square_sum p anc (unit_square p) (diagonal_square p anc pair)
    ((p.incidence.projective_plus p.moves _ _ _).mp inc)
  exact ⟨op.cancel p.origin total (op.plus_zero (product_axis sq) p.origin),
    ⟨_,_,norm_square_fixed p hs,sq⟩,p.product_nonzero nz nz sq⟩

theorem joint_first_power (p : Spine Q e f o) (d : Power Q e f a 1 b) : b=a := by
  obtain ⟨_,⟨ra,rfl⟩,m⟩ := d
  exact p.incidence.rays.single m (p.unit_left ra)

/-- The quadratic table cools even at the alleged threshold.
    The test holds already before the first frontier is reached. -/
theorem joint_square_decay (g : DiagonalClosed (Links K) K e f o)
    (two : Plus (Links K) e f e e h)
    (ag : Agree K (AtIndex (Links K) e f o h)) : Decays K e f 1 1 := by
  have p := g.1.spine
  have anc := g.1.contact
  intro m mark
  refine ⟨0,?_⟩
  intro i _ x _ d a z v u shell mz zv du
  rw [joint_first_power p zv,joint_first_power p du]
  obtain ⟨eq,sd,nd⟩ := joint_empty_shell g two ag shell
  subst a
  have iz := p.incidence.rays.single mz (p.times_zero_right mark.radial)
  have op := Seed.moves p.incidence p.moves
  have sum := op.commute p.origin (op.plus_zero (norm_square_fixed p sd).1 p.origin)
  rw [iz]
  exact ⟨(norm_test p anc _ _).mpr ⟨d,sd,sum⟩,(norm_strict p sum).mpr nd⟩

#print axioms joint_empty_shell
#print axioms joint_first_power
#print axioms joint_square_decay
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
