import NativePairedActionsDual

/-! A right partner of (a,b) has coordinates ((−b)*,a*). The two marked
axes already satisfy the same relation before imposing commutativity. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open Seed Direction Generation
open NativeIncidencePlane (Radial)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f o : X}

theorem right_axes (p : Spine Q e f o) :
    Projective.pairing Q e e f o ∧
      ∀ z, Projective.pairing Q e e e z ↔ Projective.pairing Q e f f z := by
  have m := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  have ro := zero_axis (e:=e) p.origin
  have gf := p.incidence.mark p.origin
  have ff := pair_grid p gf gf (adjoint_zero p) (adjoint_unit p)
    (p.times_zero_left ro) (p.unit_left re) (m.commute p.origin (m.plus_zero re p.origin))
  exact ⟨pair_grid p (p.row_zero re) gf (adjoint_zero p) (adjoint_unit p)
    (p.times_zero_right re) (p.times_zero_left re) (m.plus_zero ro p.origin),
    probe_pair p ((probe_equal p (p.unit_pair re) ff).mpr rfl)⟩

theorem right_partner (p : Spine Q e f o) (c : Abelian Q e f) (x : X) :
    ∃ y, Projective.pairing Q e x y o ∧
      ∀ z, Projective.pairing Q e x x z ↔ Projective.pairing Q e y y z := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨a,b,g⟩ := p.cover x
  obtain ⟨n,bn⟩ := m.solve p.origin g.2.1 (zero_axis p.origin)
  have rn := ((p.incidence.projective_plus p.moves _ _ _).mpr bn).2.1
  obtain ⟨_,ha⟩ := adjoint_exists p g.1
  obtain ⟨_,hb⟩ := adjoint_exists p g.2.1
  obtain ⟨_,hn⟩ := adjoint_exists p rn
  obtain ⟨y,j⟩ := p.incidence.make p.moves hn.1 ha.1
  obtain ⟨_,ab⟩ := p.product g.1 g.2.1
  obtain ⟨_,an⟩ := p.product g.1 rn
  have van := p.left_dist bn ab an (p.times_zero_right g.1)
  refine ⟨y,pair_grid p g j (hn.reverse p) (ha.reverse p) an (c ab) (m.commute p.origin van),?_⟩
  obtain ⟨_,aa⟩ := p.product g.1 ha.1
  obtain ⟨_,bb⟩ := p.product g.2.1 hb.1
  obtain ⟨_,nn⟩ := p.product rn hn.1
  obtain ⟨_,ho,neg⟩ := hb.negative p hn ⟨o,p.origin,bn⟩
  obtain rfl := opposite_factors p bn (p.pin ho ▸ neg) bb nn
  obtain ⟨_,sum⟩ := m.sum_exists p.origin (product_axis aa) (product_axis bb)
  have xx := pair_grid p g g ha hb aa bb sum
  have yy := pair_grid p j j (hn.reverse p) (ha.reverse p) (c nn) (c aa) (m.commute p.origin sum)
  exact probe_pair p ((probe_equal p xx yy).mpr rfl)

#print axioms right_axes
#print axioms right_partner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
