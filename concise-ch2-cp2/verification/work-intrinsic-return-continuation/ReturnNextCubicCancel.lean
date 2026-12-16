import ReturnNextCubicBase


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


/-- Two distinct evaluations identify the coefficients. -/
theorem nx_cubic_cancel (p : Spine Q e f o)
    (ne : d≠e)
    (ic : Plus Q e f i c w) (jk : Plus Q e f j k w)
    (dc : Times Q e f d c x) (dk : Times Q e f d k y)
    (ix : Plus Q e f i x t) (jy : Plus Q e f j y t) : c=k := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨a,ca⟩ := op.solve p.origin (product_axes dc).2 (product_axes dk).2
  have ra := ((p.incidence.projective_plus p.moves _ _ _).mpr ca).2.1
  rcases p.split ra with z|nz
  · exact op.single p.origin (op.plus_zero (product_axes dc).2 z) ca
  obtain ⟨b,da⟩ := p.product (product_axes dc).1 ra
  have xb := p.left_dist ca dc da dk
  have rj := ((p.incidence.projective_plus p.moves _ _ _).mpr jk).1
  obtain ⟨_,ja⟩ := op.sum_exists p.origin rj ra
  obtain ⟨_,jb⟩ := op.sum_exists p.origin rj (product_axis da)
  obtain ⟨_,uc⟩ := op.sum_exists p.origin ja.1 (product_axes dc).2
  obtain ⟨_,vx⟩ := op.sum_exists p.origin jb.1 (product_axis dc)
  obtain rfl := p.plus_assoc ja (op.commute p.origin ca) uc jk
  obtain rfl := p.plus_assoc jb (op.commute p.origin xb) vx jy
  obtain rfl := op.cancel p.origin (op.commute p.origin uc) (op.commute p.origin ic)
  obtain rfl := op.cancel p.origin (op.commute p.origin vx) (op.commute p.origin ix)
  obtain rfl := op.cancel p.origin ja jb
  exact (ne (p.cancel_right nz da (p.unit_left ra))).elim

theorem nx_cubic_double (p : Spine Q e f o) (ab : Abelian Q e f)
    (at' : Times Q e f a b c) (dd : Times Q e f d d c)
    (add : Plus Q e f a b x) (twice : Plus Q e f d d x) : a=d := by
  have op := Seed.moves p.incidence p.moves
  have ra := (product_axes at').1
  have rd := (product_axes dd).1
  obtain ⟨z,az⟩ := op.solve p.origin ra rd
  have rz := ((p.incidence.projective_plus p.moves _ _ _).mpr az).2.1
  rcases p.split rz with zero|live
  · exact op.single p.origin (op.plus_zero ra zero) az
  obtain ⟨_,zd⟩ := op.sum_exists p.origin rz rd
  obtain ⟨_,ak⟩ := op.sum_exists p.origin ra zd.1
  obtain rfl := p.plus_assoc az zd twice ak
  obtain rfl := op.cancel p.origin ak add
  obtain ⟨_,ad⟩ := p.product ra rd
  obtain ⟨_,az'⟩ := p.product ra rz
  obtain ⟨_,dz⟩ := p.product rd rz
  have l := p.left_dist (op.commute p.origin zd) ad az' at'
  have m := p.left_dist az (ab ad) dz dd
  exact p.cancel_right live (op.cancel p.origin l m ▸ az') dz

#print axioms nx_cubic_cancel
#print axioms nx_cubic_double
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
