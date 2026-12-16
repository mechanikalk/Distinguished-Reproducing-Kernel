import NativePolarTransportReciprocal

/-! The normalized edge identifies the incidence adjoint with scalar
conjugation. A single nonzero point then has a contact witnessed by
an origin-fixing parallel motion, without choosing a global reflection. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Generation
open NativeIncidencePlane (Origin Radial Conjugate)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f o x y z : X}

theorem conjugate_iff (p : Spine Q e f o) (a : Anchor Q e) :
    Conjugate Q e f x y ↔ Adjoint Q e f x y := by
  refine ⟨fun h => ?_,adjoint_conjugate p a⟩
  suffices r : Adjoint Q e f y x from r.reverse p
  apply (adjoint_iff p h.2.1 h.1).mpr
  intro t v m
  have test := h.2.2 t (product_axes m).1
  have edge := anchor_edge p.incidence p.moves a (product_axis m)
  constructor
  · intro hit
    obtain ⟨_,mul,neg⟩ := test.mp (p.symmetric hit)
    exact edge.mpr (p.incidence.rays.single mul m ▸ neg)
  · exact fun hit => p.symmetric (test.mpr ⟨v,m,edge.mp hit⟩)

theorem conjugate_total (p : Spine Q e f o) (a : Anchor Q e) (rx : Radial Q e x) :
    ∃ y, Conjugate Q e f x y := by
  obtain ⟨_,h⟩ := adjoint_exists p rx
  exact ⟨_,adjoint_conjugate p a h⟩

theorem conjugate_unique (p : Spine Q e f o) (a : Anchor Q e)
    (u : Conjugate Q e f x y) (v : Conjugate Q e f x z) : y=z :=
  adjoint_unique p ((conjugate_iff p a).mp u) ((conjugate_iff p a).mp v)

theorem axial_contact (p : Spine Q e f o) (a : Anchor Q e) (h : Adjoint Q e f x y)
    (nx : ¬ Origin Q x) :
    ∃ M u v, Generation.Parallel Q M ∧ M o o ∧ M e u ∧ M y v ∧ Q u x ∧ Q e v := by
  obtain ⟨_,v,_,rv,_,hit⟩ := a
  obtain ⟨u,ru,uv,_⟩ := p.divide_right h.1 (h.live p nx) rv
  have ux := (adjoint_evaluate p h uv (p.unit_left h.radial)).mpr hit
  obtain ⟨M,_,m,ho,mo,mu⟩ := p.scale u ru (fun hz => hz _ ux)
  obtain rfl := p.pin ho
  exact ⟨M,u,v,m,mo,mu,p.parallel_at m mo mu uv,ux,p.symmetric hit⟩

#print axioms conjugate_iff
#print axioms conjugate_total
#print axioms conjugate_unique
#print axioms axial_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
