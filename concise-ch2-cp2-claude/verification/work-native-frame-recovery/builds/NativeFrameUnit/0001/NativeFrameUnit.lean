import NativeFrameCorner
import NativeFrameProbe

/-! The corner test is exactly unit length in the second coordinate.
The derivation works without a norm assumption or global definiteness. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

structure VerticalUnit (Q : X → X → Prop) (e f g o t s : X) : Prop where
  zero : Origin Q o
  grid : Grid Q e f o t g
  star : Conjugate Q e f t s
  unit : Times Q e f t s e

variable (h : Three Q e f i)
include h

theorem VerticalUnit.nonzero (v : VerticalUnit Q e f g o t s) : ¬ Origin Q t := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  exact (p.factors_nonzero r pr v.unit (p.unit_from_reflection r)).1

theorem axis_corner_value (ho : Origin Q o) (gk : Grid Q e f e t k)
    (ct : Conjugate Q e f t s) (ra : Radial Q e a) : Pairing Q e f a k a := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  have zero := (h.drawing_arithmetic.identities o s ho ct.2.1).2.2
  exact ⟨_,_,_,_,_,_,_,_,p.on_axis ra ho,gk,p.conj_unit r,ct,
    p.times_one r ra,h.drawing_comm zero,p.plus_zero ra ho⟩

theorem vertical_corner_value (ho : Origin Q o) (gg : Grid Q e f o t g)
    (gk : Grid Q e f e t k) (ct : Conjugate Q e f t s) (prod : Times Q e f t s u) :
    Pairing Q e f g k u := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  exact ⟨_,_,_,_,_,_,_,_,gg,gk,p.conj_unit r,ct,p.times_one r (zero_axis ho),prod,
    p.commute ho (p.plus_zero (product_axis prod) ho)⟩

theorem auxiliary_unit (a : Auxiliary Q e g) : ∃ o t s, VerticalUnit Q e f g o t s := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨_,t,gg⟩ := p.grid.cover g
  obtain ⟨normal,k,corner,same⟩ := a
  obtain rfl := (vertical_normal h ho gg).mp normal
  have gk := corner_labels h ho gg corner
  obtain ⟨s,ct⟩ := p.conjugate_exists r gg.2.1
  obtain ⟨u,prod⟩ := p.product_exists r pr ct.1 ct.2.1
  have eq := probe_equal h gk same (vertical_corner_value h ho gg gk ct prod)
    (axis_corner_value h ho gk ct (.inl rfl))
  exact ⟨_,_,_,ho,gg,ct,eq ▸ prod⟩

theorem unit_auxiliary (v : VerticalUnit Q e f g o t s) : Auxiliary Q e g := by
  obtain ⟨k,gk⟩ := h.ground.2.moves.make _ _ (.inl rfl) v.star.1
  exact ⟨(vertical_normal h v.zero v.grid).mpr rfl,k,
    corner_of_labels h v.zero v.grid (v.nonzero h) gk,
    same_of_probe h gk (vertical_corner_value h v.zero v.grid gk v.star v.unit)
      (axis_corner_value h v.zero gk v.star (.inl rfl))⟩

theorem auxiliary_iff : Auxiliary Q e g ↔ ∃ o t s, VerticalUnit Q e f g o t s :=
  ⟨auxiliary_unit h,fun ⟨_,_,_,v⟩ => unit_auxiliary h v⟩

theorem auxiliary_pairing : Auxiliary Q e g ↔ Normal Q e g ∧ Pairing Q e f g g e := by
  constructor
  · intro a
    obtain ⟨o,t,s,v⟩ := auxiliary_unit h a
    obtain ⟨_,p,r,_,_⟩ := h.ground
    have oo := (h.drawing_arithmetic.identities o o v.zero (zero_axis v.zero)).2.2
    exact ⟨a.1,_,_,_,_,_,_,_,_,v.grid,v.grid,h.real_conj (h.real_zero v.zero),
      v.star,oo,v.unit,p.commute v.zero (p.plus_zero (.inl rfl) v.zero)⟩
  · rintro ⟨normal,pair⟩
    obtain ⟨_,p,r,pr,_⟩ := h.ground
    obtain ⟨o,ho⟩ := r.origin
    obtain ⟨_,t,gg⟩ := p.grid.cover g
    obtain rfl := (vertical_normal h ho gg).mp normal
    obtain ⟨s,ct⟩ := p.conjugate_exists r gg.2.1
    obtain ⟨u,prod⟩ := p.product_exists r pr ct.1 ct.2.1
    have oo := (h.drawing_arithmetic.identities _ _ ho (zero_axis ho)).2.2
    have pu : Pairing Q e f g g u := ⟨_,_,_,_,_,_,_,_,gg,gg,h.real_conj (h.real_zero ho),
      ct,oo,prod,p.commute ho (p.plus_zero (product_axis prod) ho)⟩
    exact unit_auxiliary h ⟨ho,gg,ct,p.pairing_unique r pr pu pair ▸ prod⟩

#print axioms auxiliary_iff
#print axioms auxiliary_pairing
end Concise.NativeIncidenceDiagram.LocalBook.Profile
