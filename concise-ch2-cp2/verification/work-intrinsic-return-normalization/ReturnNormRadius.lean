import ReturnNormThermal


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
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- The midpoint with the negative of a second input uses half
    the sum of the original inputs as the directed radius. -/
theorem nr_radius (p : Spine Q e f o) (mx : Plus Q e f m d x) (ym : Plus Q e f y d m)
    (yz : Plus Q e f y z o) (xz : Plus Q e f x z t) : Plus Q e f d d t := by
  have op := Seed.moves p.incidence p.moves
  have rd := ((p.incidence.projective_plus p.moves _ _ _).mpr mx).2.1
  have rz := ((p.incidence.projective_plus p.moves _ _ _).mpr yz).2.1
  obtain ⟨_,mz⟩ := op.sum_exists p.origin ym.1 rz
  obtain ⟨_,dd⟩ := op.sum_exists p.origin rd rd
  have eq := p.plus_assoc (op.commute p.origin ym) yz mz (op.plus_zero rd p.origin)
  have out := p.plus_assoc (op.commute p.origin mx) (eq ▸ mz) xz dd
  exact out.symm ▸ dd

theorem nr_radius_scale (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (su : SquareValue Q e f u) (sv : SquareValue Q e f v)
    (iu : Times Q e f i u x) (iv : Times Q e f i v z)
    (mx : Plus Q e f m d x) (ym : Plus Q e f y d m) (yz : Plus Q e f y z o) :
    ∃ b, SquareValue Q e f b ∧ Times Q e f i b d := by
  have op := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨two,ee⟩ := op.sum_exists p.origin re re
  have s2 := square_sum p anc (unit_square p) (unit_square p) ee
  have n2 := norm_sum_live p (unit_square p) (unit_square p) p.unit ee
  obtain ⟨t,uv⟩ := op.sum_exists p.origin (product_axes iu).2 (product_axes iv).2
  obtain ⟨b,rb,bt,_⟩ := p.divide_right ee.1 n2 uv.1
  have sb := square_remove p (unit_central ab) s2 n2 (ab bt) (square_sum p anc su sv uv)
  obtain ⟨_,it⟩ := p.product (product_axes iu).1 uv.1
  have dd := nr_radius p mx ym yz (p.left_dist uv iu iv it)
  have rd := ((p.incidence.projective_plus p.moves _ _ _).mpr dd).1
  obtain ⟨_,d2⟩ := p.product rd ee.1
  have eq := op.single p.origin (p.left_dist ee (p.unit_right rd) (p.unit_right rd) d2) dd
  obtain ⟨_,ib⟩ := p.product (product_axes iu).1 rb
  obtain ⟨_,ib2⟩ := p.product (product_axis ib) ee.1
  have out := p.mul_assoc ib bt ib2 it
  have e' := p.cancel_right n2 (out ▸ ib2) (eq ▸ d2)
  exact ⟨b,sb,e' ▸ ib⟩

#print axioms nr_radius
#print axioms nr_radius_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
