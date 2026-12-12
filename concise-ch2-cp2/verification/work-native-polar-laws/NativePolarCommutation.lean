import NativePolarConjugation

/-! A family meeting every radial incidence suffices to test
commutation, provided it is closed under conjugation. The conjugate
of the other endpoint multiplies the given endpoint to the central
opposite unit. Cancelling this factor transfers commutation. -/
set_option genInjectivity false
set_option maxHeartbeats 2300000
namespace Concise.NativeIncidenceDiagram.PencilMoves
open NativeIncidencePlane (Origin Radial Times Opposite Conjugate)
variable {X : Type} {Q : X → X → Prop} {e f i x y z w a m : X}
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
  (hb : ¬ Box Q)
include p r pr hb

private theorem polar_commute (hm : Opposite Q e f e m) (xa : Times Q e f x a m)
    (comm : ∀ {b c}, Times Q e f a y b → Times Q e f y a c → b=c)
    (xy : Times Q e f x y z) (yx : Times Q e f y x w) : z=w := by
  have xr : Radial Q e x := by obtain ⟨_,_,g,_⟩ := xy; exact g.1
  have yr : Radial Q e y := by obtain ⟨_,_,g,_⟩ := yx; exact g.1
  have ar : Radial Q e a := by obtain ⟨_,_,_,g,_⟩ := xa; exact g.2.1
  have mn : ¬ Origin Q m := by
    intro h
    obtain ⟨o,ho,hs⟩ := hm
    exact p.unit_from_reflection r (p.single ho hs (p.plus_zero (.inl rfl) h) ▸ ho)
  obtain ⟨b,ay⟩ := p.product_exists r pr ar yr
  obtain ⟨_,ya⟩ := p.product_exists r pr yr ar
  obtain ⟨t,ym⟩ := p.product_exists r pr yr (product_axis xa)
  obtain ⟨_,xb⟩ := p.product_exists r pr xr (product_axis ay)
  obtain ⟨_,za⟩ := p.product_exists r pr (product_axis xy) ar
  obtain ⟨_,wa⟩ := p.product_exists r pr (product_axis yx) ar
  have te := p.mul_assoc r pr hb xa ay (p.minus_one_central r pr hb hm ym) xb
  have ze := p.mul_assoc r pr hb xy ((comm ay ya).symm ▸ ya) za xb
  have we := p.mul_assoc r pr hb yx xa wa ym
  exact p.right_cancel r pr hb (p.factors_nonzero r pr xa mn).2
    ((ze.trans te.symm) ▸ za : Times Q e f z a t) (we ▸ wa)

variable (S : X → Prop)
  (closed : ∀ {x y}, S x → Conjugate Q e f x y → S y)
  (hit : ∀ x y, Radial Q e x → Radial Q e y → Q x y → S x ∨ S y)
include closed hit

private theorem commute_from_hits (y : X)
    (tested : ∀ {a b c}, S a → Times Q e f a y b → Times Q e f y a c → b=c)
    {x z w : X} (xy : Times Q e f x y z) (yx : Times Q e f y x w) : z=w := by
  have xr : Radial Q e x := by obtain ⟨_,_,g,_⟩ := xy; exact g.1
  apply p.axis_stable r (product_axis xy) (product_axis yx)
  intro diff
  have xn : ¬ Origin Q x := by
    intro xo
    have zo : Origin Q z := fun j h => (p.factors_nonzero r pr xy (fun o => o j h)).1 xo
    have wo : Origin Q w := fun j h => (p.factors_nonzero r pr yx (fun o => o j h)).2 xo
    exact diff (p.zero_unique zo wo)
  obtain ⟨t,tr,edge⟩ := p.radial_hit r pr xr xn
  rcases hit x t xr tr edge with sx | st
  · exact diff (tested sx xy yx)
  obtain ⟨a,ha⟩ := p.conjugate_exists r tr
  obtain ⟨m,xa,hm⟩ := (ha.2.2 _ xr).mp edge
  exact diff (p.polar_commute r pr hb hm xa (fun u v => tested (closed st ha) u v) xy yx)

theorem transfer_commute
    (base : ∀ {x y z}, S x → S y → Times Q e f x y z → Times Q e f y x z)
    {x y z : X} (h : Times Q e f x y z) : Times Q e f y x z := by
  have xr : Radial Q e x := by obtain ⟨_,_,g,_⟩ := h; exact g.1
  have yr : Radial Q e y := by obtain ⟨_,_,_,g,_⟩ := h; exact g.2.1
  obtain ⟨w,k⟩ := p.product_exists r pr yr xr
  suffices z=w from this.symm ▸ k
  apply p.commute_from_hits r pr hb S closed hit y _ h k
  intro a b c sa ay ya
  exact (p.commute_from_hits r pr hb S closed hit a
    (fun sb u v => (p.full_rays r pr).single (base sb sa u) v) ya ay).symm

#print axioms polar_commute
#print axioms commute_from_hits
#print axioms transfer_commute
end Concise.NativeIncidenceDiagram.PencilMoves
