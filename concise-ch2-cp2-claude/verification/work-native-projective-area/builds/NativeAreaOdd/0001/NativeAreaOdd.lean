import NativeAreaMeasure

/-! The square forgets a sign, the last factor restores it, and the
reciprocal rule carries it through the pole as well. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction
open NativeIncidencePlane (Origin Radial Opposite)
open PencilMoves (product_axis zero_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

theorem odd_fixed (p : ReciprocalPanel Q e f i) {z : X}
    (clean : ¬ Q e e) (self : Opposite Q e f z z) : Origin Q z := by
  obtain ⟨hb,g,r,s⟩ := p.toPanel
  obtain ⟨o,ho,add⟩ := self
  have rz := ((p.plus_iff _ _ _).mpr add).1
  obtain ⟨_,two⟩ := g.sum_exists ho (.inl rfl) (.inl rfl)
  have nz := fun hz => clean ((p.toPanel.edge (g.unit_pairing r)).mpr ⟨_,hz,two⟩)
  obtain ⟨_,mul⟩ := g.product_exists r s two.1 rz
  have same := g.single ho (g.right_dist r s hb two (g.one_times rz) (g.one_times rz) mul) add
  exact cancel_factor (g.full_rays r s) nz (p.mul_zero two.1 ho) (same ▸ mul) ▸ ho

theorem cube_odd (p : ReciprocalPanel Q e f i) {h t z w : X}
    (opp : Opposite Q e f h t) (g : Cube Q e h z) (l : Cube Q e t w) :
    Opposite Q e f z w := by
  obtain ⟨hb,m,r,s⟩ := p.toPanel
  obtain ⟨_,sq,out⟩ := g
  obtain ⟨_,sq',out'⟩ := l
  have hh := (p.times_iff _ _ _).mp sq
  obtain rfl := (m.full_rays r s).single ((p.times_iff _ _ _).mp sq')
    (opposite_product p opp opp hh)
  obtain ⟨o,ho,sum⟩ := opp
  exact ⟨o,ho,m.left_dist r s hb sum ((p.times_iff _ _ _).mp out)
    ((p.times_iff _ _ _).mp out') (p.mul_zero (product_axis hh) ho)⟩

theorem reciprocal_odd (p : ReciprocalPanel Q e f i) {h t z w : X}
    (opp : Opposite Q e f h t)
    (g : (Origin Q h ∧ Origin Q z) ∨ Projective.inverse Q e h z)
    (l : (Origin Q t ∧ Origin Q w) ∨ Projective.inverse Q e t w) :
    Opposite Q e f z w := by
  obtain ⟨o,ho,add⟩ := id opp
  obtain ⟨_,_,_,one⟩ := p.reciprocal_value ((p.plus_iff _ _ _).mpr add).2.1
  rcases g with ⟨hh,hz⟩|inv
  · have ht := p.moves.cancel ho add (p.moves.plus_zero (zero_axis hh) hh)
      |>.trans (p.moves.zero_unique hh ho)
    have eq := (one _ l).trans (one _ (.inl ⟨ht.symm ▸ ho,hz⟩)).symm
    exact eq.symm ▸ (show Opposite Q e f z z from ⟨z,hz,p.moves.plus_zero (zero_axis hz) hz⟩)
  · have mul := (p.inverse_iff _ _).mp inv
    obtain ⟨v,neg⟩ := p.moves.solve ho ((p.times_iff _ _ _).mpr mul).2.1 (zero_axis ho)
    have op : Opposite Q e f z v := ⟨o,ho,neg⟩
    have read := (p.inverse_iff _ _).mpr (opposite_product p opp op mul)
    exact ((one _ (.inr read)).trans (one _ l).symm) ▸ op

theorem dual_odd (p : ReciprocalPanel Q e f i) {sign : Bool} {x y u v h t z w : X}
    (a : Projective.form Q e sign x y h) (b : Projective.form Q e sign u v t)
    (opp : Opposite Q e f h t) (g : Dual Q e sign x y z) (l : Dual Q e sign u v w) :
    Opposite Q e f z w := by
  obtain ⟨_,ha,c⟩ := g
  obtain ⟨_,hb,d⟩ := l
  have one {x y r s} (f : Projective.form Q e sign x y r) (k : Projective.form Q e sign x y s) :=
    p.moves.form_unique p.reflection p.projection ((p.form_iff _ _ _ _).mp f) ((p.form_iff _ _ _ _).mp k)
  obtain rfl := one ha a
  obtain rfl := one hb b
  cases sign
  · obtain ⟨_,u,r⟩ := c
    obtain ⟨_,v,s⟩ := d
    exact reciprocal_odd p (cube_odd p opp u v) r s
  · exact cube_odd p opp c d

#print axioms odd_fixed
#print axioms cube_odd
#print axioms reciprocal_odd
#print axioms dual_odd
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
