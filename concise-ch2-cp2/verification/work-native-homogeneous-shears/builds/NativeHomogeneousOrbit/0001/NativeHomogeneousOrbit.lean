import NativeHomogeneousStrip
import NativeHomogeneousFold

/-! The shear classes on pairs descend to a composition law on diagonal panels. No representative of an entire incidence row has to be selected. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem shear_twin (p : Spine Q e f o) (gx : Grid Q e f a b x) (gu : Grid Q e f a b u)
    (y : X) : AlongColumn Q e x y u := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,_,gy⟩ := p.cover y
  exact balance_along p gx gy gu (p.times_zero_left gy.1) (p.times_zero_left gy.2.1)
    (m.plus_zero gx.1 p.origin) (m.plus_zero gx.2.1 p.origin)

theorem panel_trans (p : Spine Q e f o) (g : PanelMove Q e f o a b c d)
    (h : PanelMove Q e f o c d u v) : PanelMove Q e f o a b u v := by
  obtain ⟨_,_,_,_,ga,gb,gc,gd,left⟩ := g
  obtain ⟨_,_,_,_,hc,hd,hu,hv,right⟩ := h
  exact ⟨_,_,_,_,ga,gb,hu,hv,fun S s start => right S s
    (s.right (shear_twin p gd hd _) (s.left (shear_twin p gc hc _) (left S s start)))⟩

theorem panel_flip (p : Spine Q e f o) (g : PanelMove Q e f o a b c d) :
    PanelMove Q e f o c d a b := by
  obtain ⟨_,_,_,_,ga,gb,gc,gd,path⟩ := g
  exact ⟨_,_,_,_,gc,gd,ga,gb,shear_reflect p path⟩

theorem panel_class (p : Spine Q e f o) (comm : Abelian Q e f)
    (ab : Times Q e f a b z) (cd : Times Q e f c d w) :
    PanelMove Q e f o a b c d ↔ z=w := by
  refine ⟨fun v => p.incidence.rays.single (panel_sound p comm v ab) cd,?_⟩
  rintro rfl
  exact panel_trans p (panel_right p ab) (panel_unfold p cd)

theorem shear_class (p : Spine Q e f o) (comm : Abelian Q e f)
    (g : Strip Q e f x y z) (h : Strip Q e f u v w) :
    ShearPath Q e x y u v ↔ z=w := by
  refine ⟨fun t => area_single p (t.area p comm ((strip_iff p comm _ _ _).mp g))
    ((strip_iff p comm _ _ _).mp h),?_⟩
  rintro rfl
  exact fun S s a => shear_reflect p h.2 S s (g.2 S s a)

def PanelPin (Q : X → X → Prop) (e f o : X) :=
  ∀ z, PanelMove Q e f o e e z e → z=e

theorem panel_abelian (p : Spine Q e f o) (pin : PanelPin Q e f o) : Abelian Q e f := by
  intro x y z xy
  obtain ⟨rx,ry⟩ := product_axes xy
  rcases p.split rx with hx|nx
  · obtain rfl := p.pin hx
    exact (p.incidence.rays.single (p.times_zero_left ry) xy) ▸ p.times_zero_right ry
  rcases p.split ry with hy|ny
  · obtain rfl := p.pin hy
    exact (p.incidence.rays.single (p.times_zero_right rx) xy) ▸ p.times_zero_left rx
  obtain ⟨_,ri,ni,xi,ix,_⟩ := p.two_sided_inverse rx nx
  obtain ⟨_,rj,nj,yj,jy,_⟩ := p.two_sided_inverse ry ny
  obtain ⟨_,yx⟩ := p.product ry rx
  obtain ⟨_,ji⟩ := p.product rj ri
  obtain ⟨_,w⟩ := p.product (product_axis ji) (product_axis yx)
  have first := panel_unfold p xi
  have second := panel_balance p yx ji yj jy
  have v := pin _ (panel_trans p (panel_trans p first second) (panel_left p w))
  have inv := p.associate ji (p.inverse_undo ix xy) jy
  exact cancel_factor p.incidence.rays (p.product_nonzero nj ni ji) (v ▸ w) inv ▸ yx

theorem panel_pin_iff (p : Spine Q e f o) : PanelPin Q e f o ↔ Abelian Q e f := by
  refine ⟨panel_abelian p,fun c z v => ?_⟩
  obtain ⟨_,_,_,_,_,_,g,_⟩ := id v
  exact p.incidence.rays.single (p.unit_right g.1)
    (panel_sound p c v (p.unit_left (.inl rfl)))

#print axioms shear_twin
#print axioms panel_trans
#print axioms panel_flip
#print axioms panel_class
#print axioms shear_class
#print axioms PanelPin
#print axioms panel_abelian
#print axioms panel_pin_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
