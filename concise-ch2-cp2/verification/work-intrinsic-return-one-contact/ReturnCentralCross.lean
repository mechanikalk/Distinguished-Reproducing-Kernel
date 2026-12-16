import ReturnCentralMarked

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

/-- Regroup the four terms in a product of two sums into diagonal
and off-diagonal parts. -/
theorem zcn_expand (p : Spine Q e f o)
    (ab : Plus Q e f a b u) (cd : Plus Q e f c d v) (uv : Times Q e f u v z)
    (ac : Times Q e f a c i) (bd : Times Q e f b d j)
    (bc : Times Q e f b c x) (ad : Times Q e f a d y)
    (outer : Plus Q e f i j h) (inner : Plus Q e f x y k) : Plus Q e f h k z := by
  obtain ⟨_,uc⟩ := p.product ab.1 (product_axes ac).2
  obtain ⟨_,ud⟩ := p.product ab.1 (product_axes bd).2
  exact p.plus_medial outer inner (p.right_dist ab ac bc uc)
    ((Seed.moves p.incidence p.moves).commute p.origin (p.right_dist ab ad bd ud))
    (p.left_dist cd uc ud uv)

/-- There is no additive two-torsion on the ray. -/
theorem zcn_twice (p : Spine Q e f o) (xx : Plus Q e f x x o) : x=o := by
  have ops := Seed.moves p.incidence p.moves
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr xx).1
  obtain ⟨a,two⟩ := ops.sum_exists p.origin (a:=e) (b:=e) (.inl rfl) (.inl rfl)
  have live : ¬ Origin Q a := fun h => p.not_two ⟨_,h,two⟩
  obtain ⟨_,xa⟩ := p.product rx two.1
  have unit := p.unit_right rx
  have eq := ops.single p.origin (p.left_dist two unit unit xa) xx
  exact p.cancel_right live (eq ▸ xa) (p.times_zero_left two.1)

/-- Evaluate the forward and backward readings at a sum of a
self-adjoint h and a skew-adjoint k. The mixed terms give
(k i) h = (h i) k for the tested entry i. -/
theorem zcn_cross (p : Spine Q e f o)
    (test : ∀ {a b r s z}, Adjoint Q e f a b → Times Q e f a i r →
      Times Q e f b i s → Times Q e f r b z → Times Q e f s a z)
    (hh : Adjoint Q e f h h) (kl : Adjoint Q e f k l) (zero : Plus Q e f k l o)
    (hi : Times Q e f h i x) (ki : Times Q e f k i y) (yh : Times Q e f y h z) :
    Times Q e f x k z := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,li⟩ := p.product kl.1 (product_axes ki).2
  obtain ⟨_,hk⟩ := ops.sum_exists p.origin hh.1 kl.radial
  obtain ⟨_,hl⟩ := ops.sum_exists p.origin hh.1 kl.1
  obtain ⟨_,ui⟩ := p.product hk.1 (product_axes ki).2
  obtain ⟨_,vi⟩ := p.product hl.1 (product_axes ki).2
  obtain ⟨_,uv⟩ := p.product (product_axis ui) hl.1
  obtain ⟨_,xh⟩ := p.product (product_axis hi) hh.1
  obtain ⟨_,yl⟩ := p.product (product_axis ki) kl.1
  obtain ⟨_,xl⟩ := p.product (product_axis hi) kl.1
  obtain ⟨_,xk⟩ := p.product (product_axis hi) kl.radial
  obtain ⟨_,wh⟩ := p.product (product_axis li) hh.1
  obtain ⟨_,outer⟩ := ops.sum_exists p.origin (product_axis xh) (product_axis yl)
  obtain ⟨_,left⟩ := ops.sum_exists p.origin (product_axis yh) (product_axis xl)
  obtain ⟨_,right⟩ := ops.sum_exists p.origin (product_axis wh) (product_axis xk)
  have lhs := zcn_expand p (p.right_dist hk hi ki ui) hl uv xh yl yh xl outer left
  have rhs := zcn_expand p (p.right_dist hl hi li vi) hk
    (test (hh.add p kl hk hl) ui vi uv) xh (test kl ki li yl) wh xk outer right
  obtain rfl := ops.cancel p.origin lhs rhs
  have neg := p.right_dist zero ki li (p.times_zero_left (product_axes ki).2)
  have first := p.right_dist neg yh wh (p.times_zero_left hh.1)
  have second := p.left_dist (ops.commute p.origin zero) xl xk (p.times_zero_right (product_axis hi))
  have twice := p.plus_medial left right first second (ops.plus_zero (zero_axis p.origin) p.origin)
  have eq := ops.cancel p.origin (ops.commute p.origin (zcn_twice p twice ▸ left : Plus Q e f _ _ o)) second
  exact eq.symm ▸ xk
#print axioms zcn_expand
#print axioms zcn_twice
#print axioms zcn_cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

