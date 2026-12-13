import NativePencilOrbitGroup

/-! Multiplication by a common right factor gives three grids on one
ray. The sum of the first two grids remains silent at a perpendicular
probe. Its first coordinate therefore determines its second. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Same Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f o x a b c u v w : X}

theorem right_dist (p : Spine Q e f o) (s : Plus Q e f a b c)
    (ax : Times Q e f a x u) (bx : Times Q e f b x v) (cx : Times Q e f c x w) :
    Plus Q e f u v w := by
  obtain ⟨A,z,ga,gz,ra⟩ := ax
  obtain ⟨B,_,gb,gz',rb⟩ := bx
  obtain ⟨C,_,gc,gz'',rc⟩ := cx
  obtain ⟨k,nk,test⟩ := p.perp z
  have off : ¬ Aligned Q k e :=
    fun h => p.live (link ((p.aligned_probe nk p.unit h o z).mp test) (flip gz.2.2.1))
  have silent {y d} (gy : Grid Q e f e x y) (r : Radial Q y d) : Same Q k o d := by
    have ny : ¬ Origin Q y := fun h => p.live (link (fun t _ =>
      ⟨fun hit => (p.origin t hit).elim,fun hit => (h t hit).elim⟩) (flip gy.2.2.1))
    exact p.on_ray nk ny (link test (fun t _ => p.labels gz gy t)) r
  obtain ⟨_,h⟩ := p.moves.shifts
  obtain ⟨D,out⟩ := h.total A B
  obtain ⟨_,_,gd⟩ := p.cover D
  obtain ⟨ab,uv⟩ := p.incidence.sum_coords p.moves h.toProbeSum ga gb gd out
  obtain rfl := p.incidence.single p.moves ab s
  have sd := h.compatible nk (silent gz ra) (silent gz' rb) (h.zero p.origin o).1 out
  have rows := p.separates nk p.unit off (link (flip sd) (silent gz'' rc))
    (link (flip gd.2.2.1) gc.2.2.1)
  exact p.height gd gc rows ▸ uv

#print axioms right_dist
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Spine
