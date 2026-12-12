import NativePolarSums

/-! The opposite unit fixes the sum of a point and its left product.
Right cancellation identifies this sum as zero. Centrality then
permits reversal of the product in the radial polarity test. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram.PencilMoves
open NativeIncidencePlane (Origin Radial Plus Times Opposite Inverse Conjugate)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c u : X}
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
include p r pr

theorem right_cancel (hb : ¬ Box Q) (hn : ¬ Origin Q x)
    (h : Times Q e f y x u) (k : Times Q e f z x u) : y=z := by
  have hx : Radial Q e x := by obtain ⟨_,_,_,g,_⟩ := h; exact g.2.1
  have hy : Radial Q e y := by obtain ⟨_,_,g,_⟩ := h; exact g.1
  have hz : Radial Q e z := by obtain ⟨_,_,g,_⟩ := k; exact g.1
  obtain ⟨v,hv,_,inv,_⟩ := p.right_inverse r pr hx hn
  obtain ⟨_,prod⟩ := p.product_exists r pr (product_axis h) hv
  exact (p.mul_assoc r pr hb h inv prod (p.times_one r hy)).symm.trans
    (p.mul_assoc r pr hb k inv prod (p.times_one r hz))

theorem mul_neg_one (ha : Opposite Q e f e a) (h : Times Q e f x a z) :
    Opposite Q e f x z := by
  obtain ⟨o,ho,ha⟩ := ha
  have hx : Radial Q e x := by obtain ⟨_,_,g,_⟩ := h; exact g.1
  obtain ⟨t,ht⟩ := p.sum_exists ho hx (product_axis h)
  have zero : Times Q e f x o o := ⟨x,e,p.on_axis hx ho,p.on_axis (.inl rfl) ho,hx⟩
  have eq := (p.full_rays r pr).single (p.transport_ray ho (p.commute ho ha) ht h) zero
  exact ⟨o,ho,eq ▸ ht⟩

theorem neg_one_mul (hb : ¬ Box Q) (ha : Opposite Q e f e a) (h : Times Q e f a x z) :
    Opposite Q e f x z := by
  have ar : Radial Q e a := by obtain ⟨_,_,g,_⟩ := h; exact g.1
  have xr : Radial Q e x := by obtain ⟨_,_,_,g,_⟩ := h; exact g.2.1
  have zr := product_axis h
  obtain ⟨o,ho,hs⟩ := ha
  have opp : Opposite Q e f e a := ⟨o,ho,hs⟩
  obtain ⟨t,ht⟩ := p.product_exists r pr ar ar
  obtain ⟨w,hw,hq⟩ := p.mul_neg_one r pr opp ht
  have inv : Inverse Q e f a a :=
    p.cancel ho ((p.zero_unique hw ho) ▸ hq) (p.commute ho hs) ▸ ht
  obtain ⟨v,hv⟩ := p.product_exists r pr ar zr
  have az : Times Q e f a z x := (p.undo r pr hb inv h hv).symm ▸ hv
  obtain ⟨d,hd⟩ := p.sum_exists ho xr zr
  refine ⟨d,?_,hd⟩
  intro j hit
  obtain ⟨m,hm⟩ := p.product_exists r pr ar hd.1
  have md := p.single ho (p.left_dist r pr hb hd h az hm) (p.commute ho hd)
  have ae := p.right_cancel r pr hb (fun hz => hz j hit) (md ▸ hm) (p.one_times hd.1)
  have xz := (p.full_rays r pr).single (p.one_times xr) (ae ▸ h)
  have xa : Times Q e f x a z := ae.symm ▸ (xz ▸ p.times_one r xr)
  obtain ⟨q,hq,hn⟩ := p.mul_neg_one r pr opp xa
  exact hq _ (p.single ho hd hn ▸ hit)

theorem minus_one_central (hb : ¬ Box Q) (ha : Opposite Q e f e a)
    (h : Times Q e f x a z) : Times Q e f a x z := by
  have ar : Radial Q e a := by obtain ⟨_,_,_,g,_⟩ := h; exact g.2.1
  have xr : Radial Q e x := by obtain ⟨_,_,g,_⟩ := h; exact g.1
  obtain ⟨v,hv⟩ := p.product_exists r pr ar xr
  obtain ⟨o,ho,hs⟩ := p.neg_one_mul r pr hb ha hv
  obtain ⟨w,hw,ht⟩ := p.mul_neg_one r pr ha h
  exact p.cancel ho hs ((p.zero_unique hw ho) ▸ ht) ▸ hv

#print axioms right_cancel
#print axioms mul_neg_one
#print axioms neg_one_mul
#print axioms minus_one_central
end Concise.NativeIncidenceDiagram.PencilMoves
