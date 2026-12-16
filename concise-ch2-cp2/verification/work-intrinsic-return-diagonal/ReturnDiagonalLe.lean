import ReturnDiagonalBound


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
variable {n : X}
variable {g : X}

/-- Since b is square-valued, b lies below three times b. The
    common positive factor three can then be cancelled before
    removing the extra unit. -/
theorem dg_le (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (sb : SquareValue Q e f b) (ed : Plus Q e f e d n) (nn : Plus Q e f n n l)
    (ln : Plus Q e f l n g) (gb : NormBelow Q e f g b) : NormBelow Q e f d b := by
  have op := Seed.moves p.incidence p.moves
  have cen : NormsCentral Q e f := unit_central ab
  have re : Radial Q e e := .inl rfl
  obtain ⟨a,ee⟩ := op.sum_exists p.origin re re
  obtain ⟨t,ae⟩ := op.sum_exists p.origin ee.1 re
  have sa := square_sum p anc (unit_square p) (unit_square p) ee
  have st := square_sum p anc sa (unit_square p) ae
  have nt := norm_sum_live p sa (unit_square p)
    (norm_sum_live p (unit_square p) (unit_square p) p.unit ee) ae
  obtain ⟨_,an⟩ := p.product ee.1 ed.1
  obtain rfl := op.single p.origin nn
    (p.right_dist ee (p.unit_left ed.1) (p.unit_left ed.1) an)
  obtain ⟨_,tn⟩ := p.product ae.1 ed.1
  obtain rfl := op.single p.origin ln (p.right_dist ae an (p.unit_left ed.1) tn)
  have rb := (norm_square_fixed p sb).1
  obtain ⟨_,tb⟩ := p.product ae.1 rb
  have bt := norm_mul p cen sb (p.unit_right rb) (ab tb) ⟨a,sa,op.commute p.origin ae⟩
  have nb := (norm_mul_iff p cen st nt tn tb).mp (norm_trans p anc gb bt)
  exact norm_trans p anc ⟨e,unit_square p,op.commute p.origin ed⟩ nb

#print axioms dg_le
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
