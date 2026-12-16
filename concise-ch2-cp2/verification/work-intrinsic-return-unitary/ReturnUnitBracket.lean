import ReturnMeetTower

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

/-- For a self-adjoint a and skew i the sum ai + ia is skew.
Commuting this sum with i cancels the middle term and gives
(ai)i = i(ia). No commutativity for an arbitrary product is used. -/
theorem uc_slide (p : Spine Q e f o)
    (sk : ∀ {x a y b}, Adjoint Q e f x a → Plus Q e f x a o →
      Adjoint Q e f y b → Plus Q e f y b o → CommutesAt Q e f x y)
    (aa : Adjoint Q e f a a) (ij : Adjoint Q e f i j) (z : Plus Q e f i j o)
    (ai : Times Q e f a i u) (ia : Times Q e f i a v) (ui : Times Q e f u i t) :
    Times Q e f i v t := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨b,ja⟩ := p.product ij.1 aa.1
  obtain ⟨c,aj⟩ := p.product aa.1 ij.1
  have vb := p.right_dist z ia ja (p.times_zero_left aa.1)
  have uc := p.left_dist z ai aj (p.times_zero_right aa.1)
  obtain ⟨s,uv⟩ := ops.sum_exists p.origin (product_axis ai) (product_axis ia)
  obtain ⟨d,bc⟩ := ops.sum_exists p.origin (product_axis ja) (product_axis aj)
  have sd := (aa.product p ij ai ja).add p (ij.product p aa ia aj) uv bc
  have neg := p.plus_medial uv (ops.commute p.origin bc) uc vb
    (ops.plus_zero (zero_axis p.origin) p.origin)
  obtain ⟨_,is',si⟩ := sk ij z sd neg
  obtain ⟨_,iu⟩ := p.product ij.radial (product_axis ai)
  obtain ⟨_,iv⟩ := p.product ij.radial (product_axis ia)
  have vi := p.associate ia ai iu
  exact ops.cancel p.origin (p.left_dist uv iu iv is')
    (ops.commute p.origin (p.right_dist uv ui vi si)) ▸ iv

/-- The commutator t = ai − ia is self-adjoint and satisfies
ti + it = 0. The difference is expressed using j = −i. -/
theorem uc_bracket (p : Spine Q e f o)
    (sk : ∀ {x a y b}, Adjoint Q e f x a → Plus Q e f x a o →
      Adjoint Q e f y b → Plus Q e f y b o → CommutesAt Q e f x y)
    (aa : Adjoint Q e f a a) (ij : Adjoint Q e f i j) (z : Plus Q e f i j o)
    (ai : Times Q e f a i u) (ia : Times Q e f i a v) :
    ∃ t, Adjoint Q e f t t ∧ Plus Q e f v t u ∧
      ∀ x y, Times Q e f t i x → Times Q e f i t y → Plus Q e f x y o := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨b,ja⟩ := p.product ij.1 aa.1
  have vb := p.right_dist z ia ja (p.times_zero_left aa.1)
  have ub := aa.product p ij ai ja
  obtain ⟨t,s⟩ := ops.sum_exists p.origin ub.radial ub.1
  have adj := ub.add p (ub.reverse p) s (ops.commute p.origin s)
  have vt := add_chain p vb (ops.commute p.origin s)
    (ops.commute p.origin (ops.plus_zero ub.radial p.origin))
  refine ⟨t,adj,vt,?_⟩
  intro x y ti it
  obtain ⟨_,ui⟩ := p.product ub.radial ij.radial
  have iv := uc_slide p sk aa ij z ai ia ui
  obtain ⟨_,iu⟩ := p.product ij.radial ub.radial
  have vi := p.associate ia ai iu
  have s1 := p.right_dist vt vi ti ui
  have s2 := p.left_dist vt iv it iu
  obtain ⟨_,xy⟩ := ops.sum_exists p.origin (product_axis ti) (product_axis it)
  exact ops.cancel p.origin (add_chain p s1 xy s2)
    (ops.plus_zero (product_axis iu) p.origin) ▸ xy

#print axioms uc_slide
#print axioms uc_bracket
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
