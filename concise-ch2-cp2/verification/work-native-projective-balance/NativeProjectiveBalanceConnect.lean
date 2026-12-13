import NativeProjectiveBalanceRight
import NativeProjectiveBalanceSpread

/-! Each pairing fibre is connected by changing one point at a time.
When the second height vanishes, the second mark gives an intermediate
column. Otherwise a right division gives a direct change to the first mark. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open Seed Direction Generation
open NativeIncidencePlane (Grid)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y a b : X}

def Slots (Q : X → X → Prop) (e : X) (K : X → X → X → Prop) :=
  (∀ x y u a, Projective.pairing Q e x y a → Projective.pairing Q e u y a →
    ∀ z, K x y z ↔ K u y z) ∧
  (∀ x y v a, Projective.pairing Q e x y a → Projective.pairing Q e x v a →
    ∀ z, K x y z ↔ K x v z)

variable (p : Spine Q e f o)
include p

theorem slot_axes (g : Grid Q e f a b x) :
    Projective.pairing Q e x e a ∧ Projective.pairing Q e x f b := by
  have m := Seed.moves p.incidence p.moves
  exact ⟨pair_grid p g (p.row_zero (.inl rfl)) (adjoint_unit p) (adjoint_zero p)
      (p.unit_right g.1) (p.times_zero_right g.2.1) (m.plus_zero g.1 p.origin),
    pair_grid p g (p.incidence.mark p.origin) (adjoint_zero p) (adjoint_unit p)
      (p.times_zero_right g.1) (p.unit_right g.2.1)
      (m.commute p.origin (m.plus_zero g.2.1 p.origin))⟩

theorem slots_unit (h : Slots Q e K) (g : Projective.pairing Q e x y a) (z : X) :
    K x y z ↔ K a e z := by
  have m := Seed.moves p.incidence p.moves
  have last {u} (ue : Projective.pairing Q e u e a) :=
    h.1 u e a a ue (p.unit_pair g.1) z
  obtain ⟨c,d,gy⟩ := p.cover y
  obtain ⟨_,hc⟩ := adjoint_exists p gy.1
  rcases p.split gy.2.1 with hd|nd
  · obtain rfl := p.pin hd
    obtain ⟨_,_,gx⟩ := p.cover x
    obtain ⟨_,pr⟩ := p.product gx.1 hc.1
    have sum := m.plus_zero (product_axis pr) p.origin
    have eq := pair_unique p (pair_grid p gx gy hc (adjoint_zero p) pr
      (p.times_zero_right gx.2.1) sum) g
    obtain ⟨u,gu⟩ := p.incidence.make p.moves gx.1 g.1
    have uy := pair_grid p gu gy hc (adjoint_zero p) pr (p.times_zero_right g.1) sum
    have uf := (slot_axes p gu).2
    obtain ⟨v,gv⟩ := p.incidence.make p.moves g.1 g.1
    obtain ⟨ve,vf⟩ := slot_axes p gv
    have ua : Projective.pairing Q e u y a := eq ▸ uy
    exact (h.1 x y u a g ua z).trans ((h.2 u y f a ua uf z).trans
      ((h.1 u f v a uf vf z).trans ((h.2 v f e a vf ve z).trans (last ve))))
  · obtain ⟨_,hd⟩ := adjoint_exists p gy.2.1
    obtain ⟨_,pr⟩ := p.product g.1 hc.1
    obtain ⟨_,sum⟩ := m.solve p.origin (product_axis pr) g.1
    have rt := ((p.incidence.projective_plus p.moves _ _ _).mpr sum).2.1
    obtain ⟨_,rb,bd,_⟩ := p.divide_right hd.1 (hd.live p nd) rt
    obtain ⟨u,gu⟩ := p.incidence.make p.moves g.1 rb
    have uy := pair_grid p gu gy hc hd pr bd sum
    have ue := (slot_axes p gu).1
    exact (h.1 x y u a g uy z).trans ((h.2 u y e a uy ue z).trans (last ue))

theorem slots_probes (h : Slots Q e K) : PreservesProbes Q K := by
  intro x y u v same z
  obtain ⟨_,_,g,_⟩ := pair_value p x y
  exact (slots_unit p h g z).trans (slots_unit p h ((probe_pair p same _).mp g) z).symm

theorem slots_iff : Slots Q e K ↔ PreservesProbes Q K :=
  ⟨slots_probes p, fun h =>
    ⟨fun x y u _ g j => h x y u y ((probe_equal p g j).mpr rfl),
      fun x y v _ g j => h x y x v ((probe_equal p g j).mpr rfl)⟩⟩

#print axioms Slots
#print axioms slot_axes
#print axioms slots_unit
#print axioms slots_probes
#print axioms slots_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
