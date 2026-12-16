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

/-- A product equal to the opposite unit is independent of the
factor order, even before any general commutativity law. -/
theorem flip_polar (hb : ¬ Box Q) (ha : Opposite Q e f e a)
    (h : Times Q e f x y a) : Times Q e f y x a := by
  have ar := product_axis h
  have xr : Radial Q e x := by obtain ⟨_,_,g,_⟩ := h; exact g.1
  have yr : Radial Q e y := by obtain ⟨_,_,_,g,_⟩ := h; exact g.2.1
  have an : ¬ Origin Q a := by
    intro ho
    obtain ⟨v,hv,hs⟩ := ha
    exact p.unit_from_reflection r (p.single hv hs (p.plus_zero (.inl rfl) ho) ▸ hv)
  have xn := (p.factors_nonzero r pr h an).1
  obtain ⟨u,ur,_,_,ux,_⟩ := p.two_sided_inverse r pr hb xr xn
  obtain ⟨_,ua⟩ := p.product_exists r pr ur ar
  have au := p.minus_one_central r pr hb ha ((p.undo r pr hb ux h ua).symm ▸ ua)
  obtain ⟨_,yx⟩ := p.product_exists r pr yr xr
  exact p.mul_assoc r pr hb au ux yx (p.times_one r ar) ▸ yx

theorem conj_involutive (hb : ¬ Box Q) (h : Conjugate Q e f x y) :
    Conjugate Q e f y x := by
  have copy := r
  obtain ⟨g,ge,_,_,test⟩ := copy
  have eq := ((Reflection.graph p.grid r.origin p.make g ge test x y).mp h).2
  refine ⟨h.2.1,h.1,fun w hw => ?_⟩
  obtain ⟨v,rfl⟩ := g.onto w
  have vr := (g.radial e v).mpr (by rw [ge]; exact hw)
  rw [eq]
  have symm : Q v x ↔ Q x v := ⟨p.grid.reverse _ _ h.1,p.grid.reverse _ _ vr⟩
  apply ((g.respects v x).symm.trans (symm.trans (test v x vr h.1))).trans
  exact ⟨fun ⟨_,t,a⟩ => ⟨_,p.flip_polar r pr hb a t,a⟩,
    fun ⟨_,t,a⟩ => ⟨_,p.flip_polar r pr hb a t,a⟩⟩

omit pr
theorem conj_map : ∃ g : Relabel Q Q, g.send e=e ∧ g.send f=f ∧
    ∀ {x y}, Conjugate Q e f x y → g.send x=y := by
  have ho := r.origin
  obtain ⟨g,ge,gf,_,test⟩ := r
  exact ⟨g,ge,gf,fun h => ((Reflection.graph p.grid ho p.make g ge test _ _).mp h).2.symm⟩

theorem conj_plus (hx : Conjugate Q e f x a) (hy : Conjugate Q e f y b)
    (hz : Conjugate Q e f z c) : Plus Q e f x y z ↔ Plus Q e f a b c := by
  obtain ⟨g,ge,gf,m⟩ := p.conj_map r
  have eq := g.plus e f x y z
  rw [ge,gf,m hx,m hy,m hz] at eq
  exact eq

theorem conj_times (hx : Conjugate Q e f x a) (hy : Conjugate Q e f y b)
    (hz : Conjugate Q e f z c) : Times Q e f x y z ↔ Times Q e f a b c := by
  obtain ⟨g,ge,gf,m⟩ := p.conj_map r
  have eq := g.times e f x y z
  rw [ge,gf,m hx,m hy,m hz] at eq
  exact eq

theorem conj_opposite (hx : Conjugate Q e f x a) (hy : Conjugate Q e f y b) :
    Opposite Q e f x y ↔ Opposite Q e f a b := by
  obtain ⟨g,ge,gf,m⟩ := p.conj_map r
  have eq := g.opposite e f x y
  rw [ge,gf,m hx,m hy] at eq
  exact eq

theorem conj_inverse (hx : Conjugate Q e f x a) (hy : Conjugate Q e f y b) :
    Inverse Q e f x y ↔ Inverse Q e f a b := by
  obtain ⟨g,ge,gf,m⟩ := p.conj_map r
  have eq := g.inverse e f x y
  rw [ge,gf,m hx,m hy] at eq
  exact eq

#print axioms right_cancel
#print axioms mul_neg_one
#print axioms neg_one_mul
#print axioms minus_one_central
#print axioms flip_polar
#print axioms conj_involutive
#print axioms conj_map
#print axioms conj_plus
#print axioms conj_times
#print axioms conj_opposite
#print axioms conj_inverse
end Concise.NativeIncidenceDiagram.PencilMoves
