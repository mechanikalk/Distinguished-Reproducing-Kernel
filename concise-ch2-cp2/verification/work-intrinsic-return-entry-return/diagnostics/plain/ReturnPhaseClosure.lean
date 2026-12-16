import ReturnParallelArithmetic

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- A test on two norm readings only. No order of their factors is
prescribed. Their product must itself equal its adjoint. -/
theorem zph_norms (p : Spine Q e f o)
    (test : ∀ {a b c}, SquareValue Q e f a → SquareValue Q e f b →
      Times Q e f a b c → Adjoint Q e f c c) : NormsCentral Q e f := by
  apply norms_central p
  intro a b c d u v z ac bd au bv uv
  obtain ⟨w,vu⟩ := p.product (product_axis bv) (product_axis au)
  have adj := (ac.product p (ac.reverse p) au au).product p
    (bd.product p (bd.reverse p) bv bv) uv vu
  exact adjoint_unique p adj (test ⟨_,_,ac,au⟩ ⟨_,_,bd,bv⟩ uv) ▸ vu

/-- Roots of unitary scalars are unitary. The negative alternative
for their squared norm would make a sum of two norms zero. -/
theorem zph_lift (p : Spine Q e f o) (m : NormsCentral Q e f)
    (xx : Times Q e f x x a) (ab : Adjoint Q e f a b) (unit : Times Q e f a b e) :
    ∃ y, Adjoint Q e f x y ∧ Times Q e f x y e := by
  obtain ⟨y,adj⟩ := adjoint_exists p (product_axes xx).1
  obtain ⟨_,yy⟩ := p.product adj.1 adj.1
  obtain rfl := adjoint_unique p (adj.product p adj xx yy) ab
  obtain ⟨n,xy⟩ := p.product adj.radial adj.1
  obtain ⟨_,nn⟩ := p.product (product_axis xy) (product_axis xy)
  have eq := p.incidence.rays.single (square_combine p m adj xy xy xx yy nn) unit
  rcases uc_sign p (eq ▸ nn : Times Q e f n n e) with rfl|neg
  · exact ⟨_,adj,xy⟩
  have one : SquareValue Q e f e := ⟨_,_,adjoint_unit p,p.unit_left (.inl rfl)⟩
  exact (norm_sum_live p one ⟨_,_,adj,xy⟩ p.unit
    ((Seed.moves p.incidence p.moves).commute p.origin neg) p.origin).elim

/-- A unitary motion carrying one reading to its adjoint carries the
adjoint back. Taking its square therefore removes the orientation. -/
theorem zph_swap (p : Spine Q e f o) (ij : Adjoint Q e f i j)
    (xy : Adjoint Q e f x y) (unit : Times Q e f x y e)
    (xi : Times Q e f x i z) (jx : Times Q e f j x z) :
    ∃ w, Times Q e f x j w ∧ Times Q e f i x w := by
  obtain ⟨_,jy⟩ := p.product ij.1 xy.1
  obtain ⟨_,yi⟩ := p.product xy.1 ij.radial
  obtain rfl := adjoint_unique p (xy.product p ij xi jy) ((ij.reverse p).product p xy jx yi)
  obtain ⟨_,xj⟩ := p.product xy.radial ij.1
  obtain ⟨_,ix⟩ := p.product ij.radial xy.radial
  have live := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr unit) p.unit).2
  have xyi := commute_reassociate p unit yi (p.unit_left ij.radial)
  have eq := p.cancel_right live (p.associate xj jy xyi)
    (p.associate ix unit (p.unit_right ij.radial))
  exact ⟨_,xj,eq.symm ▸ ix⟩

#print axioms zph_norms
#print axioms zph_lift
#print axioms zph_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

