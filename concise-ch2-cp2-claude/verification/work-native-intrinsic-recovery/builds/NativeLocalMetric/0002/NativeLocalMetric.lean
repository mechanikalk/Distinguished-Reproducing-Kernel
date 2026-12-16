import NativeLocalInverse

/-! Evaluate the signed metric relations directly on the marked radial.
The denominator must have a genuine inverse. Its nonvanishing is
precisely the domain condition for each of the two readings. -/
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidenceDiagram.PencilMoves
open NativeIncidencePlane (Radial Plus Times Pairing Conjugate)
variable {X : Type} {Q : X → X → Prop} {e f i x y z q t : X} {s : Bool}

theorem product_axis (h : Times Q e f x y z) : Radial Q e z := by
  obtain ⟨_,_,hg,_⟩ := h
  exact hg.2.1

theorem signed_axis (h : SignedForm Q e f s x y z) : Radial Q e z := by
  obtain ⟨b,_,hz⟩ := h
  cases s with
  | false =>
    change Plus Q e f b z e at hz
    obtain ⟨_,_,_,hg,_⟩ := hz
    exact hg.2.1
  | true =>
    change Plus Q e f e b z at hz
    exact hz.1

variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
include p r

theorem conjugate_exists (hx : Radial Q e x) : ∃ z, Conjugate Q e f x z := by
  have origin := r.origin
  obtain ⟨m,he,_,_,test⟩ := r
  exact ⟨m.send x,(Reflection.graph p.grid origin p.make m he test x _).mpr ⟨hx,rfl⟩⟩

theorem metric_complement (h : Metric Q e f s x y q t) : Plus Q e f q t e := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,diff⟩ := h
  exact p.commute ho diff

include pr

theorem pairing_exists (x y : X) : ∃ z, Pairing Q e f x y z := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨a,b,hx⟩ := p.grid.cover x
  obtain ⟨c,d,hy⟩ := p.grid.cover y
  obtain ⟨u,hu⟩ := p.conjugate_exists r hy.1
  obtain ⟨v,hv⟩ := p.conjugate_exists r hy.2.1
  obtain ⟨m,hm⟩ := p.product_exists r pr hx.1 hu.2.1
  obtain ⟨n,hn⟩ := p.product_exists r pr hx.2.1 hv.2.1
  obtain ⟨z,hz⟩ := p.sum_exists ho (product_axis hm) (product_axis hn)
  exact ⟨z,a,b,c,d,u,v,m,n,hx,hy,hu,hv,hm,hn,hz⟩

theorem signed_exists (s : Bool) (x y : X) : ∃ a, SignedForm Q e f s x y a := by
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨b,hb⟩ := p.pairing_exists r pr x y
  have axis : Radial Q e b := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hz⟩ := hb
    exact hz.1
  cases s with
  | false =>
    obtain ⟨a,ha⟩ := p.solve ho axis (.inl rfl)
    exact ⟨a,b,hb,ha⟩
  | true =>
    obtain ⟨a,ha⟩ := p.sum_exists ho (.inl rfl) axis
    exact ⟨a,b,hb,ha⟩

theorem denominator_exists (s : Bool) (x y : X) : ∃ d, Denominator Q e f s x y d := by
  obtain ⟨a,ha⟩ := p.signed_exists r pr s x x
  obtain ⟨b,hb⟩ := p.signed_exists r pr s y y
  obtain ⟨d,hd⟩ := p.product_exists r pr (signed_axis ha) (signed_axis hb)
  exact ⟨d,a,ha,b,hb,hd⟩

theorem metric_iff (s : Bool) (x y : X) :
    MetricDomain Q e f s x y ↔ ∃ q t, Metric Q e f s x y q t := by
  constructor
  · rintro ⟨d,hd,hn⟩
    have axis : Radial Q e d := by
      obtain ⟨_,_,_,_,h⟩ := hd
      exact product_axis h
    obtain ⟨_,ho⟩ := r.origin
    obtain ⟨w,hw,_,inv,_⟩ := p.right_inverse r pr axis hn
    obtain ⟨a,ha⟩ := p.signed_exists r pr s x y
    obtain ⟨b,hb⟩ := p.conjugate_exists r (signed_axis ha)
    obtain ⟨c,hc⟩ := p.product_exists r pr hb.1 hb.2.1
    obtain ⟨t,ht⟩ := p.product_exists r pr (product_axis hc) hw
    obtain ⟨q,hq⟩ := p.solve ho (product_axis ht) (.inl rfl)
    exact ⟨q,t,d,hd,w,inv,a,ha,b,hb,c,hc,ht,hq⟩
  · rintro ⟨_,_,d,hd,_,inv,_⟩
    exact ⟨d,hd,(p.factors_nonzero r pr inv (p.unit_from_reflection r)).1⟩

theorem quadrance_iff (s : Bool) (x y : X) :
    MetricDomain Q e f s x y ↔ ∃ q, Quadrance Q e f s x y q :=
  p.metric_iff r pr s x y

theorem spread_iff (s : Bool) (x y : X) :
    MetricDomain Q e f s x y ↔ ∃ t, Spread Q e f s x y t := by
  apply (p.metric_iff r pr s x y).trans
  constructor
  · rintro ⟨q,t,h⟩
    exact ⟨t,q,h⟩
  · rintro ⟨t,q,h⟩
    exact ⟨q,t,h⟩

#print axioms product_axis
#print axioms signed_axis
#print axioms conjugate_exists
#print axioms metric_complement
#print axioms pairing_exists
#print axioms signed_exists
#print axioms denominator_exists
#print axioms metric_iff
#print axioms quadrance_iff
#print axioms spread_iff
end Concise.NativeIncidenceDiagram.PencilMoves
