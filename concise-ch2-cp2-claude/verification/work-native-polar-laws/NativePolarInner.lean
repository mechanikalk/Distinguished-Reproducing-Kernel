import NativePolarRight

/-! The equation x·u = u·y describes an inner automorphism without
choosing a function on points. When u is fixed or negated by
reflection, the equation also respects reflection. Commuting with
the imaginary mark then fixes every finite drawing. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Plus Times Opposite Conjugate)
open PencilMoves (product_axis zero_axis drawn_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i u x y z a b c o : X}

def Inner (Q : X → X → Prop) (e f u x y : X) :=
  ∃ z, Times Q e f x u z ∧ Times Q e f u y z

structure InnerTest (Q : X → X → Prop) (e f i u : X) : Prop where
  moves : PencilMoves Q e f
  mirror : Reflection Q e f i
  project : Projection Q e f
  no_box : ¬ Box Q
  radial : Radial Q e u
  nonzero : ¬ Origin Q u
  sign : ∃ v, Conjugate Q e f u v ∧ (v=u ∨ Opposite Q e f u v)
  imag : Inner Q e f u i i

theorem Inner.axes (h : Inner Q e f u x y) : Radial Q e x ∧ Radial Q e y := by
  obtain ⟨_,⟨_,_,g,_⟩,_,_,_,k,_⟩ := h
  exact ⟨g.1,k.2.1⟩

namespace InnerTest
variable (h : InnerTest Q e f i u)
include h

theorem total (hx : Radial Q e x) : ∃ y, Inner Q e f u x y := by
  obtain ⟨z,t⟩ := h.moves.product_exists h.mirror h.project hx h.radial
  obtain ⟨y,_,r,_⟩ := h.moves.divide h.project h.radial h.nonzero (product_axis t)
  exact ⟨y,z,t,r⟩

theorem single (hx : Inner Q e f u x y) (hy : Inner Q e f u x z) : y=z := by
  obtain ⟨_,ha,hb⟩ := hx
  obtain ⟨_,hc,hd⟩ := hy
  have g := h.moves.full_rays h.mirror h.project
  exact cancel_factor g h.nonzero (g.single ha hc ▸ hb) hd

theorem zero (ho : Origin Q o) : Inner Q e f u o o := by
  obtain ⟨_,t⟩ := h.moves.make e u (.inl rfl) h.radial
  exact ⟨o,⟨o,_,h.moves.on_axis (zero_axis ho) ho,t,zero_axis ho⟩,
    u,e,h.moves.on_axis h.radial ho,h.moves.on_axis (.inl rfl) ho,h.radial⟩

theorem unit : Inner Q e f u e e :=
  ⟨u,h.moves.one_times h.radial,h.moves.times_one h.mirror h.radial⟩

theorem add (hx : Inner Q e f u x a) (hy : Inner Q e f u y b)
    (hz : Plus Q e f x y z) (hc : Plus Q e f a b c) : Inner Q e f u z c := by
  obtain ⟨_,t,s⟩ := hx
  obtain ⟨_,v,w⟩ := hy
  obtain ⟨_,ho⟩ := h.mirror.origin
  obtain ⟨_,zu⟩ := h.moves.product_exists h.mirror h.project hz.1 h.radial
  obtain ⟨_,uc⟩ := h.moves.product_exists h.mirror h.project h.radial hc.1
  have eq := h.moves.single ho (h.moves.right_dist h.mirror h.project h.no_box hz t v zu)
    (h.moves.left_dist h.mirror h.project h.no_box hc s w uc)
  exact ⟨_,eq ▸ zu,uc⟩

theorem mul (hx : Inner Q e f u x a) (hy : Inner Q e f u y b)
    (hz : Times Q e f x y z) (hc : Times Q e f a b c) : Inner Q e f u z c := by
  have xr := hx.axes.1
  have br := hy.axes.2
  obtain ⟨_,xu,ua⟩ := hx
  obtain ⟨_,yu,ub⟩ := hy
  obtain ⟨_,zu⟩ := h.moves.product_exists h.mirror h.project (product_axis hz) h.radial
  obtain ⟨_,uc⟩ := h.moves.product_exists h.mirror h.project h.radial (product_axis hc)
  obtain ⟨_,left⟩ := h.moves.product_exists h.mirror h.project (product_axis xu) br
  obtain ⟨_,right⟩ := h.moves.product_exists h.mirror h.project xr (product_axis yu)
  have eq := (h.moves.mul_assoc h.mirror h.project h.no_box hz yu zu right).trans
    (h.moves.mul_assoc h.mirror h.project h.no_box xu ub left right).symm
  exact ⟨_,eq.trans (h.moves.mul_assoc h.mirror h.project h.no_box ua hc left uc) ▸ zu,uc⟩

private theorem zero_sign (ho : Origin Q o) (hx : Radial Q e x) :
    Times Q e f x o o ∧ Times Q e f o x o := by
  obtain ⟨_,t⟩ := h.moves.make e x (.inl rfl) hx
  exact ⟨⟨x,e,h.moves.on_axis hx ho,h.moves.on_axis (.inl rfl) ho,hx⟩,
    o,_,h.moves.on_axis (zero_axis ho) ho,t,zero_axis ho⟩

theorem star (hx : Inner Q e f u x y)
    (ha : Conjugate Q e f x a) (hb : Conjugate Q e f y b) : Inner Q e f u a b := by
  obtain ⟨_,xu,uy⟩ := hx
  obtain ⟨_,hz⟩ := h.moves.conjugate_exists h.mirror (product_axis xu)
  obtain ⟨v,hv,sign⟩ := h.sign
  have av := (h.moves.conj_times h.mirror ha hv hz).mp xu
  have vb := (h.moves.conj_times h.mirror hv hb hz).mp uy
  rcases sign with rfl | ⟨_,ho,hs⟩
  · exact ⟨_,av,vb⟩
  obtain ⟨_,au⟩ := h.moves.product_exists h.mirror h.project ha.2.1 h.radial
  obtain ⟨_,ub⟩ := h.moves.product_exists h.mirror h.project h.radial hb.2.1
  have l := h.moves.left_dist h.mirror h.project h.no_box hs au av (h.zero_sign ho ha.2.1).1
  have r := h.moves.right_dist h.mirror h.project h.no_box hs ub vb (h.zero_sign ho hb.2.1).2
  have eq := h.moves.cancel ho (h.moves.commute ho l) (h.moves.commute ho r)
  exact ⟨_,eq ▸ au,ub⟩

theorem fixed (hx : Drawn Q e f i x) : Inner Q e f u x x := by
  obtain ⟨t,ht⟩ := hx
  induction t generalizing x with
  | zero => exact h.zero ht
  | one => exact (show x=e from ht).symm ▸ h.unit
  | imag => exact (show x=i from ht).symm ▸ h.imag
  | add _ _ ih jh =>
    obtain ⟨_,ha,_,hb,hs⟩ := ht
    exact h.add (ih ha) (jh hb) hs hs
  | mul _ _ ih jh =>
    obtain ⟨_,ha,_,hb,hs⟩ := ht
    exact h.mul (ih ha) (jh hb) hs hs
  | neg t ih =>
    have xr := drawn_axis h.mirror ⟨.neg t,ht⟩
    obtain ⟨a,ha,o,ho,hs⟩ := ht
    obtain ⟨_,hy⟩ := h.total xr
    obtain ⟨_,s⟩ := h.moves.sum_exists ho (ih ha).axes.1 hy.axes.2
    have eq := h.single (h.add (ih ha) hy hs s) (h.zero ho)
    have yx := h.moves.cancel ho (eq ▸ s) hs
    exact yx ▸ hy
  | inv t ih =>
    have xr := drawn_axis h.mirror ⟨.inv t,ht⟩
    obtain ⟨a,ha,hs⟩ := ht
    obtain ⟨_,hy⟩ := h.total xr
    obtain ⟨_,s⟩ := h.moves.product_exists h.mirror h.project (ih ha).axes.1 hy.axes.2
    have eq := h.single (h.mul (ih ha) hy hs s) h.unit
    have nz := (h.moves.factors_nonzero h.mirror h.project hs
      (h.moves.unit_from_reflection h.mirror)).1
    have yx := cancel_factor (h.moves.full_rays h.mirror h.project) nz (eq ▸ s) hs
    exact yx ▸ hy

#print axioms total
#print axioms single
#print axioms star
#print axioms fixed
end InnerTest
end Concise.NativeIncidenceDiagram
