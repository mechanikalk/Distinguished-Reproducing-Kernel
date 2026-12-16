import NativePolarDrawing

/-! The two roots of the opposite unit. The radial definition itself
separates equality with the unit from absence of a common target.
Translating a difference to the unit thus decides the split used in
cancelling a factor. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Plus Times Opposite Conjugate)
open PencilMoves (zero_axis drawn_axis product_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i x y j m : X}

theorem PencilMoves.axis_eq_or_ne (p : PencilMoves Q e f) (r : Reflection Q e f i)
    (hx : Radial Q e x) (hy : Radial Q e y) : x=y ∨ x≠y := by
  obtain ⟨o,ho⟩ := r.origin
  have er : Radial Q e e := .inl rfl
  obtain ⟨d,hd⟩ := p.solve ho hx hy
  obtain ⟨t,ht⟩ := p.sum_exists ho er ((p.vertical ho).mpr hd).axes.2.1
  rcases ht.1 with eq|none
  · have dz := p.cancel ho ht (eq ▸ p.plus_zero er ho : Plus Q e f e o t)
    exact .inl (p.single ho (p.plus_zero hx (dz.symm ▸ ho)) hd)
  · refine .inr (fun eq => p.unit_from_reflection r ?_)
    have dz := p.cancel ho hd (eq ▸ p.plus_zero hx ho : Plus Q e f x o y)
    have te := p.single ho ht (p.plus_zero er (dz.symm ▸ ho))
    exact fun z hz => none ⟨z,hz,te.symm ▸ hz⟩

namespace LocalBook.Three
variable (h : Three Q e f i)
include h

theorem opposite_distinct (opp : Opposite Q e f i j) : i≠j := by
  rintro rfl
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨o,ho,hs⟩ := opp
  have ir := drawn_axis r ⟨.imag,(rfl : i=i)⟩
  obtain ⟨_,two⟩ := p.sum_exists ho (.inl rfl) (.inl rfl)
  obtain ⟨_,t⟩ := p.product_exists r pr ir two.1
  have z : Times Q e f i o o := ⟨i,e,p.on_axis ir ho,p.on_axis (.inl rfl) ho,ir⟩
  have eq := p.single ho (p.left_dist r pr h.no_box two (p.times_one r ir) (p.times_one r ir) t) hs
  exact h.two_nonzero two ((cancel_factor (p.full_rays r pr) h.imag_nonzero (eq ▸ t) z).symm ▸ ho)

theorem roots (opp : Opposite Q e f i j) (ii : Times Q e f i i m) (x : X) :
    Times Q e f x x m ↔ x=i ∨ x=j := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨o,ho,hs⟩ := opp
  have ir := drawn_axis r ⟨.imag,(rfl : i=i)⟩
  have zero {v : X} (hv : Radial Q e v) : Times Q e f v o o :=
    ⟨v,e,p.on_axis hv ho,p.on_axis (.inl rfl) ho,hv⟩
  constructor
  · intro xx
    have xr : Radial Q e x := by obtain ⟨_,_,g,_⟩ := xx; exact g.1
    rcases p.axis_eq_or_ne r xr ir with eq|diff
    · exact .inl eq
    obtain ⟨y,hy⟩ := p.solve ho ir xr
    have yn : ¬ Origin Q y := fun hz => diff (p.single ho hy (p.plus_zero ir hz))
    have yr := ((p.vertical ho).mpr hy).axes.2.1
    obtain ⟨_,xi⟩ := p.product_exists r pr xr ir
    obtain ⟨_,xy⟩ := p.product_exists r pr xr yr
    obtain ⟨_,yi⟩ := p.product_exists r pr yr ir
    obtain ⟨_,yj⟩ := p.product_exists r pr yr ((p.vertical ho).mpr hs).axes.2.1
    have a := p.left_dist r pr h.no_box hy xi xy xx
    have b := p.right_dist r pr h.no_box hy ii yi xi
    have c := p.left_dist r pr h.no_box hs yi yj (zero yr)
    obtain ⟨_,d⟩ := p.sum_exists ho b.1 (product_axis yj)
    have q := p.cancel ho a (p.add_assoc r pr h.no_box b c d (p.plus_zero (product_axis ii) ho) ▸ d)
    exact .inr (cancel_factor (p.full_rays r pr) yn (q ▸ h.drawing_comm xy) yj)
  · rintro (rfl|rfl)
    · exact ii
    have jr := ((p.vertical ho).mpr hs).axes.2.1
    obtain ⟨_,ij⟩ := p.product_exists r pr ir jr
    obtain ⟨_,jj⟩ := p.product_exists r pr jr jr
    have a := p.left_dist r pr h.no_box hs ii ij (zero ir)
    have b := p.left_dist r pr h.no_box hs (h.drawing_comm ij) jj (zero jr)
    exact p.cancel ho b (p.commute ho a) ▸ jj

theorem same_square (g : Three Q e f j) (hm : Opposite Q e f e m) : Times Q e f j j m := by
  obtain ⟨_,⟨_,hz,t⟩,jj⟩ := g.square
  obtain ⟨_,ho,s⟩ := hm
  have p := h.ground.2.moves
  exact p.cancel ho (p.zero_unique hz ho ▸ t) s ▸ jj

#print axioms PencilMoves.axis_eq_or_ne
#print axioms opposite_distinct
#print axioms roots
#print axioms same_square
end LocalBook.Three
end Concise.NativeIncidenceDiagram
