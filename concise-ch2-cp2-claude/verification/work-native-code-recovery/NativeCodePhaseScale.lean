import NativeCodeMirror

/-! Scalar multiplication specified by its effect on the first slot
of the pairing. Pairing with the two basis points reads the two
coordinates, so the pairing rule and the grid rule are equivalent. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Conjugate Pairing AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z w u v a b c d o : X}

/-- Test the phase against every point, holding the test point fixed. -/
def PhaseTurn (Q : X → X → Prop) (e f i x y : X) :=
  ∀ z u v, Pairing Q e f x z u → Pairing Q e f y z v → Times Q e f i u v

variable {j : X} (h : Three Q e f i)
include h

theorem pair_first (gx : Grid Q e f a b x) : Pairing Q e f x e a := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have one := p.on_axis (.inl rfl) ho
  have z : Times Q e f b o o := ⟨b,e,p.on_axis gx.2.1 ho,one,gx.2.1⟩
  exact ⟨_,_,_,_,_,_,_,_,gx,one,p.conj_unit r,h.real_conj (h.real_zero ho),
    p.times_one r gx.1,z,p.plus_zero gx.1 ho⟩

theorem pair_second (gx : Grid Q e f a b x) : Pairing Q e f x f b := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have second := p.mark_from_projection t (p.unit_from_reflection r) ho
  have z : Times Q e f a o o := ⟨a,e,p.on_axis gx.1 ho,p.on_axis (.inl rfl) ho,gx.1⟩
  exact ⟨_,_,_,_,_,_,_,_,gx,second,h.real_conj (h.real_zero ho),p.conj_unit r,
    z,p.times_one r gx.2.1,p.commute ho (p.plus_zero gx.2.1 ho)⟩

theorem phase_coordinates (g : PhaseTurn Q e f j x y)
    (gx : Grid Q e f a b x) (gy : Grid Q e f c d y) :
    Times Q e f j a c ∧ Times Q e f j b d :=
  ⟨g e a c (pair_first h gx) (pair_first h gy),
   g f b d (pair_second h gx) (pair_second h gy)⟩

theorem phase_scale (rj : Radial Q e j) :
    PhaseTurn Q e f j x y ↔ Scale Q e f j x y := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  constructor
  · intro g
    obtain ⟨_,_,gx⟩ := p.grid.cover x
    obtain ⟨_,_,gy⟩ := p.grid.cover y
    obtain ⟨m,n⟩ := phase_coordinates h g gx gy
    exact ⟨rj,_,_,_,_,gx,m,n,gy⟩
  · exact fun s _ _ _ => p.gram_scale r t h.no_box s

theorem phase_iff_scale : PhaseTurn Q e f i x y ↔ Scale Q e f i x y :=
  phase_scale h (term_axis h (t:=.imag) rfl)

theorem phase_exists (x : X) : ∃ y, PhaseTurn Q e f i x y := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,s⟩ := p.gram_multiple r t (term_axis h (t:=.imag) rfl) x
  exact ⟨_,(phase_iff_scale h).mpr s⟩

theorem phase_unit : PhaseTurn Q e f i e i := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have ir := term_axis h (t:=.imag) rfl
  have one := p.on_axis (.inl rfl) ho
  have g := p.on_axis ir ho
  exact (phase_iff_scale h).mpr ⟨ir,_,_,_,_,one,p.times_one r ir,⟨i,e,g,one,ir⟩,g⟩

#print axioms PhaseTurn
#print axioms pair_first
#print axioms pair_second
#print axioms phase_coordinates
#print axioms phase_scale
#print axioms phase_iff_scale
#print axioms phase_exists
#print axioms phase_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile
