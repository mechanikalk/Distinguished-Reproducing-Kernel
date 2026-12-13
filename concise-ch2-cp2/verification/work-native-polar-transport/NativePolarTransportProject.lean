import NativePolarTransportBase

/-! Each probe with live first coordinate reads any point on the first axis
at a unique place. Slice its perpendicular ray after exchanging the axes,
then slide the second coordinate to the origin. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction
open NativeIncidencePlane (Origin Radial Same Grid)
variable {X : Type} {Q : X → X → Prop} {e f o k x u v : X}
variable (p : Spine Q e f o)
include p

theorem live_nonzero (live : ¬ Same Q e o k) : ¬ Origin Q k := by
  intro h
  obtain rfl := p.pin h
  exact live ident

theorem project_to_axis (live : ¬ Same Q e o k) (y : X) :
    ∃ z, Radial Q e z ∧ Same Q k z y := by
  have nk := live_nonzero p live
  obtain ⟨l,nl,s⟩ := p.perp k
  obtain ⟨_,d,ef,_,_⟩ := p.exchange
  obtain ⟨a,al⟩ := d.right l
  have na : ¬ Same Q e o a := by
    intro h
    have rl := (p.low l).mpr (d.same ef (p.bridge_pin d) al h)
    exact live ((p.change rl nl o k).mp s)
  obtain ⟨b,by'⟩ := d.right y
  obtain ⟨_,rt,tb⟩ := p.read b
  obtain ⟨_,r,tw⟩ := p.slice na rt
  obtain ⟨_,wu,_,ru⟩ := d.ray al r
  have uy := d.same ef wu by' (link (flip tw) tb)
  have ku := p.on_ray nk nl (p.reciprocal_probe nl nk s) ru
  obtain ⟨_,m,mo⟩ := p.origin_slide nk ku
  obtain ⟨_,mz⟩ := m.onto y
  exact ⟨_,(p.low _).mpr ((m.compare p.upright mo mz).mpr uy),m.along mz⟩

theorem project_unique (live : ¬ Same Q e o k) (ru : Radial Q e u) (rv : Radial Q e v)
    (uv : Same Q k u v) : u=v := by
  have diff : ¬ Aligned Q f k := fun h => live ((p.vertical k).mpr h)
  have flat := link (flip ((p.low u).mp ru)) ((p.low v).mp rv)
  exact p.axis rv (p.separates p.upright (live_nonzero p live) diff flat uv)

theorem adjoint_exists (rx : Radial Q e x) : ∃ z, Adjoint Q e f x z := by
  obtain ⟨_,g⟩ := p.incidence.make p.moves (a:=e) (.inl rfl) rx
  obtain ⟨_,r,h⟩ := project_to_axis p (p.live_grid g (fun t => p.unit t.1)) f
  exact ⟨_,r,_,g,h⟩

theorem adjoint_unique (a : Adjoint Q e f x u) (b : Adjoint Q e f x v) : u=v := by
  obtain ⟨ru,k,gk,ku⟩ := a
  obtain ⟨rv,l,gl,lv⟩ := b
  have hk := p.live_grid gk (fun t => p.unit t.1)
  have hl := p.live_grid gl (fun t => p.unit t.1)
  have same := p.aligned_probe (live_nonzero p hk) (live_nonzero p hl)
    ⟨k,.inl rfl,p.labels gk gl⟩ v f
  exact project_unique p hk ru rv (link ku (flip (same.mpr lv)))

#print axioms live_nonzero
#print axioms project_to_axis
#print axioms project_unique
#print axioms adjoint_exists
#print axioms adjoint_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
