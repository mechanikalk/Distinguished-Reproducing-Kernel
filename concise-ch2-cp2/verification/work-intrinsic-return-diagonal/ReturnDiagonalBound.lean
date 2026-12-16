import ReturnLanguageSolution
import ReturnLanguageGap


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

/-- The two gaps from d and its negative to b have square-valued
    product. This product is precisely the gap from d² to b². The identity
    itself requires neither an anchor nor a square witness for b. -/
theorem dg_bound (p : Spine Q e f o) (ab : Abelian Q e f)
    (bb : Times Q e f b b k) (dd : Times Q e f d d z)
    (dn : Plus Q e f d n o) (db : NormBelow Q e f d b) (nb : NormBelow Q e f n b) :
    NormBelow Q e f z k := by
  obtain ⟨x,sx,dx⟩ := db
  obtain ⟨y,sy,ny⟩ := nb
  have op := Seed.moves p.incidence p.moves
  have rd := (product_axes dd).1
  have rb := (product_axes bb).1
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr dx).2.1
  have ry := ((p.incidence.projective_plus p.moves _ _ _).mpr ny).2.1
  obtain ⟨_,dy⟩ := op.sum_exists p.origin rd rb
  obtain rfl := p.plus_assoc dn ny (op.commute p.origin (op.plus_zero ry p.origin)) dy
  obtain ⟨t,xy⟩ := p.product rx ry
  obtain ⟨_,xd⟩ := p.product rx rd
  obtain ⟨_,xb⟩ := p.product rx rb
  obtain ⟨_,db'⟩ := p.product rd rb
  have gap := p.left_dist dy xd xb xy
  have upper := p.right_dist dx db' xb bb
  have lower := p.left_dist dx dd (ab xd) db'
  obtain ⟨_,total⟩ := op.sum_exists p.origin (product_axis dd) (product_axis xy)
  obtain rfl := p.plus_assoc lower gap upper total
  exact ⟨t,square_product p (unit_central ab) sx sy xy,total⟩

#print axioms dg_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
