import NativeGenerationDilationAxis

/-! A probe meeting the first unit lies on every nonzero horizontal
ray. The comparison at such a probe detects a translated difference.
This gives radiality of any two horizontal points using only shifts,
and axis tests. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Same Grid)
variable {X : Type} {Q : X → X → Prop} {e f x y z k a b u v : X}

namespace ShiftFrame
variable (h : ShiftFrame Q e f)
include h

theorem unit_neighbor (rx : Radial Q e x) (ry : Radial Q e y)
    (hx : Q e x) (hy : Q e y) : x=y := by
  have compare {w t : X} (rw : Radial Q e w) (q : Q e w) (rt : Radial Q e t) :
      Q w t ↔ t=e :=
    ⟨fun g => (rt.resolve_right fun bad => bad ⟨w,q,h.reverse rw g⟩).symm,
      fun eq => eq.symm ▸ h.reverse (.inl rfl) q⟩
  exact h.axis_unique rx ry (fun _ rt => (compare rx hx rt).trans (compare ry hy rt).symm)

theorem first_probe (rx : Radial Q e x) (ry : Radial Q e y) (hy : Q e y) : Radial Q x y := by
  rcases h.decide_axis rx ry with eq|ne
  · exact .inl eq
  right
  rintro ⟨w,wx,wy⟩
  obtain ⟨u,_,g⟩ := h.cover w
  have ux := (g.2.2.1 _ rx).mpr (h.reverse rx wx)
  have uy := (g.2.2.1 _ ry).mpr (h.reverse ry wy)
  have eq := g.1.resolve_right fun no => no ⟨y,hy,uy⟩
  exact ne (h.unit_neighbor rx ry (eq.symm ▸ ux) hy)

theorem detect_unit (rk : Radial Q e k) (rx : Radial Q e x)
    (agree : Same Q k e x) : e=x := by
  apply rx.resolve_right
  intro apart
  obtain ⟨_,ho⟩ := h.origin
  apply h.unit
  apply h.detect
  intro t ht edge
  rcases ht with r|r
  · exact apart ⟨t,edge,(agree t (h.first_probe rk r edge)).mp edge⟩
  · exact ho _ ((h.low ho (.inl rfl) _ r).mpr edge)

theorem detect_axis (rk : Radial Q e k) (nk : ¬ Origin Q k)
    (rx : Radial Q e x) (ry : Radial Q e y) (agree : Same Q k x y) : x=y := by
  obtain ⟨z,rz,cmp⟩ := h.at_unit rx ry
  have eq := h.detect_unit rk rz ((cmp k nk).mp agree)
  subst z
  exact h.axis_unique rx ry ((cmp e h.unit).mpr ident)

theorem chord (rx : Radial Q e x) (ry : Radial Q e y) (q : Q x k) (r : Q y k) : Same Q k x y := by
  intro t rt
  have eq {w : X} (rw : Radial Q e w) (a : Q w k) (b : Q w t) : k=t :=
    rt.resolve_right fun no => no ⟨w,h.reverse rw a,h.reverse rw b⟩
  exact ⟨fun g => eq rx q g ▸ r,fun g => eq ry r g ▸ q⟩

theorem axis_chain (rx : Radial Q e x) (ry : Radial Q e y) : Radial Q x y := by
  rcases h.decide_axis rx ry with eq|ne
  · exact .inl eq
  right
  rintro ⟨w,wx,wy⟩
  obtain ⟨u,_,g⟩ := h.cover w
  have ux := (g.2.2.1 _ rx).mpr (h.reverse rx wx)
  have uy := (g.2.2.1 _ ry).mpr (h.reverse ry wy)
  exact ne (h.detect_axis g.1 (fun bad => bad _ ux) rx ry
    (h.chord rx ry (h.reverse g.1 ux) (h.reverse g.1 uy)))

end ShiftFrame
#print axioms ShiftFrame.first_probe
#print axioms ShiftFrame.detect_unit
#print axioms ShiftFrame.axis_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
