import NativeGenerationTriangle

/-! A unit point incident with the first unit is its opposite.
Only scalar norm separation is needed to eliminate the second
coordinate. Pairing against this point reverses the sign. -/
set_option genInjectivity false
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
open Seed Direction
open NativeIncidencePlane (Origin Radial Grid Pairing Opposite AddPoint)
open PencilMoves (gram_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i a b v x : X}

variable (p : ReciprocalPanel Q e f i)
include p

theorem axis_of_first (g : Grid Q e f a b x) (unit : Pairing Q e f x x e)
    (na : NormGraph Q e f a e) : x=a := by
  obtain ⟨_,m,r,t⟩ := p.toPanel
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨_,nb⟩ := Basis.norm_axis p g.2.1
  obtain ⟨_,sum⟩ := m.sum_exists ho (.inl rfl) (norm_output nb)
  obtain rfl := m.pairing_unique r t (Basis.grid_pair p g na nb sum) unit
  have eq := m.cancel ho sum (m.plus_zero (.inl rfl) ho)
  obtain ⟨_,cb,mul⟩ := nb
  have zero := (m.norm_zero r t cb (p.drawing_comm mul)).mp (eq.symm ▸ ho)
  exact p.incidence.strip _ _ _ zero g

theorem diameter (unit : Pairing Q e f v v e) (hit : Q v e) : Opposite Q e f e v := by
  obtain ⟨a,_,g⟩ := p.incidence.cover v
  have neg := (p.toPanel.edge (Direction.pair_first p g)).mp hit
  obtain ⟨_,ca⟩ := p.moves.conjugate_exists p.reflection g.1
  have cn := (p.moves.conj_opposite p.reflection (p.moves.conj_unit p.reflection) ca).mp neg
  have na : NormGraph Q e f a e :=
    ⟨_,ca,Direction.opposite_product p cn neg (p.moves.one_times (.inl rfl))⟩
  exact (axis_of_first p g unit na).symm ▸ neg

theorem neg_pair (neg : Opposite Q e f e v) (xe : Pairing Q e f x e a)
    (xv : Pairing Q e f x v b) : Opposite Q e f a b := by
  obtain ⟨hb,m,r,t⟩ := p.toPanel
  obtain ⟨o,ho,sum⟩ := neg
  have zero := zero_axis (e:=e) ho
  have add : AddPoint Q e f e v o := ⟨_,_,_,_,_,_,p.incidence.axis ho (.inl rfl),
    p.incidence.axis ho ((p.plus_iff _ _ _).mpr sum).2.1,sum,m.plus_zero zero ho,
    p.incidence.axis ho zero⟩
  obtain ⟨_,ca⟩ := m.conjugate_exists r (gram_axis xe)
  obtain ⟨_,cb⟩ := m.conjugate_exists r (gram_axis xv)
  exact (m.conj_opposite r ca cb).mpr ⟨o,ho,m.gram_add r t hb add
    (p.hermitian xe ca) (p.hermitian xv cb) (p.zero_pair ho x)⟩

#print axioms axis_of_first
#print axioms diameter
#print axioms neg_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Generation
