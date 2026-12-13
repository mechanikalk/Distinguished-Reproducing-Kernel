import NativePencilOrbitPlane

/-! Exchange the two coordinates of a product. The factor on the right
now sets the first coordinate of the direction point and the product
sets the section. Projection solves for the remaining height. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Times Corner)
variable {X : Type} {Q S : X → X → Prop} {e f o a b c d x y z t : X}
variable (p : Spine Q e f o)
include p

theorem Spine.exchange_grid (g : Bridge Q Q S) (ef : S e f) (fe : S f e)
    (fix : ∀ {k x}, Corner Q e f k → Radial Q k x → S x x)
    (gx : Grid Q e f a b x) (xy : S x y) : Grid Q e f b a y := by
  obtain ⟨_,_,ck,rv,bv,xv⟩ := gx.2.2.2
  obtain ⟨_,_,cl,rw,aw⟩ := p.diag_point gx.1
  exact ⟨gx.2.1,gx.1,link bv (flip (g.same fe xy (fix ck rv) xv)),
    _,_,cl,rw,aw,g.same ef xy (fix cl rw) (link (flip gx.2.2.1) aw)⟩

theorem Spine.exchange_ray (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (r : Radial Q x y) : ∃ u v, Grid Q e f b a u ∧ Grid Q e f d c v ∧ Radial Q u v := by
  obtain ⟨_,g,ef,fe,fix⟩ := p.exchange
  obtain ⟨_,xu⟩ := g.left x
  obtain ⟨_,yv,_,uv⟩ := g.ray xu r
  exact ⟨_,_,p.exchange_grid g ef fe fix gx xu,p.exchange_grid g ef fe fix gy yv,uv⟩

theorem Spine.horizontal_section (x z t : X) : Times Q e f x z t ↔
    ∃ u v, Grid Q e f z e u ∧ Grid Q e f t x v ∧ Radial Q v u := by
  constructor
  · rintro ⟨_,_,gv,gu,r⟩
    obtain ⟨_,_,hu,hv,s⟩ := p.exchange_ray gu gv r
    exact ⟨_,_,hu,hv,swap_radial s⟩
  · rintro ⟨_,_,gu,gv,r⟩
    obtain ⟨_,_,hv,hu,s⟩ := p.exchange_ray gv gu r
    exact ⟨_,_,hv,hu,swap_radial s⟩

theorem Spine.divide_right (rz : Radial Q e z) (nz : ¬ Origin Q z) (rt : Radial Q e t) :
    ∃ x, Radial Q e x ∧ Times Q e f x z t ∧ ∀ y, Times Q e f y z t → y=x := by
  obtain ⟨u,gu⟩ := p.incidence.make p.moves rz (.inl rfl)
  obtain ⟨v,x,gv,r,single⟩ := p.projection _ _ _ t gu (fun a => nz a.1) rt
  refine ⟨x,gv.2.1,(p.horizontal_section _ _ _).mpr ⟨u,v,gu,gv,r⟩,?_⟩
  intro y prod
  obtain ⟨_,_,hu,hv,s⟩ := (p.horizontal_section _ _ _).mp prod
  exact single _ _ _ hu hv s

theorem Spine.cancel_right (nz : ¬ Origin Q z) (h : Times Q e f x z t)
    (j : Times Q e f y z t) : x=y := by
  obtain ⟨_,_,gx,gz,_⟩ := id h
  obtain ⟨_,_,_,single⟩ := p.divide_right gz.2.1 nz gx.2.1
  exact (single _ h).trans (single _ j).symm

#print axioms Spine.exchange_grid
#print axioms Spine.exchange_ray
#print axioms Spine.horizontal_section
#print axioms Spine.divide_right
#print axioms Spine.cancel_right
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
