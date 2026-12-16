import NativeRayShift
import NativeRayShear
import NativeRayVertex
import NativeRaySide

/-! The two spread products are equal even for collinear triples. No division by a spread is required. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n : X}

open PencilMoves (product_axis)
variable {d h j l : X}

theorem ray_first (r : RayReading Q e x y s t) : Radial Q e s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,add⟩ := r
  exact add.2.1

variable (p : Spine Q e f o)
include p

theorem ray_remainder (xx : Projective.pairing Q e x x a) (yy : Projective.pairing Q e y y b)
    (xy : Projective.pairing Q e x y j) (yx : Projective.pairing Q e y x l)
    (den : Times Q e f a b d) (cross : Times Q e f j l h)
    (r : RayReading Q e x y s t) (sd : Times Q e f s d w) : Plus Q e f h w d := by
  obtain ⟨_,td,ts⟩ := (ray_balance p xx yy xy yx den cross).mp r
  exact p.right_dist ts td sd (p.unit_left (product_axis den))

theorem ray_spread_law (c : Abelian Q e f) (sum : IntrinsicSum Q x z y)
    (yy : Projective.pairing Q e y y b) (zz : Projective.pairing Q e z z d)
    (r : RayReading Q e x y s t) (k : RayReading Q e x z u v) :
    ∃ h, Times Q e f s b h ∧ Times Q e f u d h := by
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  obtain ⟨_,_,xy,_⟩ := pair_value p x y
  obtain ⟨_,_,yx,_⟩ := pair_value p y x
  obtain ⟨_,_,xz,_⟩ := pair_value p x z
  obtain ⟨_,_,zx,_⟩ := pair_value p z x
  obtain ⟨_,den⟩ := p.product xx.1 yy.1
  obtain ⟨_,ad⟩ := p.product xx.1 zz.1
  obtain ⟨_,cross⟩ := p.product xy.1 yx.1
  obtain ⟨_,mn⟩ := p.product xz.1 zx.1
  obtain ⟨_,sb⟩ := p.product (ray_first r) yy.1
  obtain ⟨_,ud⟩ := p.product (ray_first k) zz.1
  obtain ⟨_,sa⟩ := p.product (product_axis sb) xx.1
  obtain ⟨_,ua⟩ := p.product (product_axis ud) xx.1
  have gap := ray_remainder p xx yy xy yx den cross r (c (p.associate den (c sb) (c sa)))
  have small := ray_remainder p xx zz xz zx ad mn k (c (p.associate ad (c ud) (c ua)))
  have big := ray_shear p c sum xx yy zz xy yx xz zx den ad cross mn small
  have eq := (Seed.moves p.incidence p.moves).cancel p.origin big gap
  have same := p.cancel_right ((diagonal_live p xx).mp (ray_live p r).1) (eq ▸ ua) sa
  exact ⟨_,sb,same ▸ ud⟩

theorem vertex_spread_law (c : Abelian Q e f) (r : VertexReading Q e x y z s t)
    (k : VertexReading Q e y x z u v) (bq : SideQuadrance Q e x z b)
    (dq : SideQuadrance Q e y z d) :
    ∃ h, Times Q e f s b h ∧ Times Q e f u d h := by
  obtain ⟨_,_,xy,xz,g⟩ := r
  obtain ⟨_,_,yx,yz,l⟩ := k
  exact ray_spread_law p c (ray_triangle p xy xz yz)
    ((side_read p xz).mp bq) ((side_read p yz).mp dq) g
    (ray_change p c l (ray_live p g).1 (ray_reverse p yx xy))

#print axioms ray_first
#print axioms ray_remainder
#print axioms ray_spread_law
#print axioms vertex_spread_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
