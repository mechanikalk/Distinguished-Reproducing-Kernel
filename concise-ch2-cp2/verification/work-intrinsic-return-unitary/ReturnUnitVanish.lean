import ReturnUnitBracket
import ReturnUnitAniso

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

variable {r : X}

/-- For a self-adjoint root r of t, the two terms of j(ti + it)
are exactly the norms of ri and ir. Here j = i* = −i.
Anisotropy now forces the root to vanish. -/
theorem uc_vanish (p : Spine Q e f o)
    (sk : ∀ {x a y b}, Adjoint Q e f x a → Plus Q e f x a o →
      Adjoint Q e f y b → Plus Q e f y b o → CommutesAt Q e f x y)
    (ij : Adjoint Q e f i j) (z : Plus Q e f i j o) (ni : ¬ Origin Q i)
    (adj : Adjoint Q e f r r)
    (anti : ∀ x y, Times Q e f t i x → Times Q e f i t y → Plus Q e f x y o)
    (rr : Times Q e f r r t) : t=o := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨u,ri⟩ := p.product adj.1 ij.radial
  obtain ⟨v,ir⟩ := p.product ij.radial adj.1
  obtain ⟨b,jr⟩ := p.product ij.1 adj.1
  obtain ⟨c,rj⟩ := p.product adj.1 ij.1
  have ub := adj.product p ij ri jr
  have vc := ij.product p adj ir rj
  obtain ⟨_,ui⟩ := p.product ub.radial ij.radial
  have iv := uc_slide p sk adj ij z ri ir ui
  obtain ⟨_,ci⟩ := p.product vc.1 ij.radial
  obtain ⟨_,jv⟩ := p.product ij.1 vc.radial
  have eq := ops.cancel p.origin
    (p.right_dist (p.left_dist z ri rj (p.times_zero_right adj.1))
      ui ci (p.times_zero_left ij.radial))
    (p.right_dist z iv jv (p.times_zero_left vc.radial))
  obtain ⟨_,ti⟩ := p.product (product_axis rr) ij.radial
  obtain ⟨_,it⟩ := p.product ij.radial (product_axis rr)
  obtain ⟨_,jx⟩ := p.product ij.1 (product_axis ti)
  obtain ⟨_,jy⟩ := p.product ij.1 (product_axis it)
  have bu := p.associate jr (mul_chain p rr ri ti) jx
  have vr := p.associate ir rr it
  have cr := p.associate jv vr jy
  have cv := mul_chain p (eq ▸ ci : Times Q e f c i _) ir cr
  have zero := p.left_dist (anti _ _ ti it) jx jy (p.times_zero_right ij.1)
  have gone := (uc_aniso_pair p ub vc bu cv zero).1
  obtain rfl := p.cancel_right ni (gone ▸ ri) (p.times_zero_left ij.radial)
  exact p.incidence.rays.single rr (p.times_zero_left (zero_axis p.origin))

#print axioms uc_vanish
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
