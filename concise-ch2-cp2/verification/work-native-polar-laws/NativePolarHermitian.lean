import NativePolarDomains
import NativePolarDrawing

/-! Exchange the arguments of the pairing by reflecting each term.
Both signs of the form obey this law. Normalization then fixes each
reading under conjugation, even off the compact sign. -/
set_option genInjectivity false
set_option maxHeartbeats 2400000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Plus Times Conjugate Pairing Opposite Inverse)
variable {X : Type} {Q : X → X → Prop} {e f i x y z w q t : X} {s : Bool}

namespace PencilMoves
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
include p r

theorem conj_unit : Conjugate Q e f e e := by
  obtain ⟨g,ge,_,m⟩ := p.conj_map r
  obtain ⟨_,c⟩ := p.conjugate_exists r (.inl rfl)
  exact (m c).symm.trans ge ▸ c

theorem unit_pairing : Pairing Q e f e e e := by
  obtain ⟨o,ho⟩ := r.origin
  have er : Radial Q e e := .inl rfl
  have ro : Radial Q e o := zero_axis ho
  obtain ⟨j,cj⟩ := p.conjugate_exists r ro
  obtain ⟨v,hv⟩ := p.make e j er cj.2.1
  exact ⟨e,o,e,o,e,j,e,o,p.on_axis er ho,p.on_axis er ho,p.conj_unit r,cj,
    p.times_one r er,⟨o,v,p.on_axis ro ho,hv,zero_axis ho⟩,p.plus_zero er ho⟩

include pr

theorem boundary (y : X) : ¬ MetricDomain Q e f false e y :=
  fun h => ((p.negative_domain r pr e y).mp h).1 (p.unit_pairing r)

theorem fixed_product (cx : Conjugate Q e f x x) (cy : Conjugate Q e f y y)
    (h : Times Q e f x y z) : Conjugate Q e f z z := by
  obtain ⟨_,c⟩ := p.conjugate_exists r (product_axis h)
  exact (p.full_rays r pr).single ((p.conj_times r cx cy c).mp h) h ▸ c

theorem fixed_inverse (cx : Conjugate Q e f x x) (h : Inverse Q e f x y) :
    Conjugate Q e f y y := by
  have ry : Radial Q e y := by obtain ⟨_,_,_,g,_⟩ := h; exact g.2.1
  obtain ⟨_,c⟩ := p.conjugate_exists r ry
  have nx := (p.factors_nonzero r pr h (p.unit_from_reflection r)).1
  exact cancel_factor (p.full_rays r pr) nx ((p.conj_inverse r cx c).mp h) h ▸ c

theorem spread_zero (m : Metric Q e f s x y q t) :
    Origin Q t ↔ ∃ a, SignedForm Q e f s x y a ∧ Origin Q a := by
  obtain ⟨_,_,_,inv,a,ha,_,c,_,prod,div,_⟩ := m
  have nz := (p.factors_nonzero r pr inv (p.unit_from_reflection r)).2
  constructor
  · intro hz
    refine ⟨a,ha,(p.norm_zero r pr c prod).mp ?_⟩
    intro u hu
    exact ((p.product_nonzero r pr div).mpr ⟨fun o => o u hu,nz⟩) hz
  · rintro ⟨_,hb,ho⟩
    obtain rfl := p.form_unique r pr ha hb
    intro u hu
    exact (p.factors_nonzero r pr div (fun o => o u hu)).1 ((p.norm_zero r pr c prod).mpr ho)

theorem zero_compact_form (hz : Pairing Q e f x y z) :
    (∃ a, SignedForm Q e f true x y a ∧ Origin Q a) ↔ Opposite Q e f e z := by
  constructor
  · rintro ⟨a,⟨_,hp,hs⟩,ha⟩
    obtain rfl := p.pairing_unique r pr hz hp
    exact ⟨a,ha,hs⟩
  · rintro ⟨a,ha,hs⟩
    exact ⟨a,⟨z,hz,hs⟩,ha⟩

#print axioms conj_unit
#print axioms unit_pairing
#print axioms boundary
#print axioms fixed_product
#print axioms fixed_inverse
#print axioms spread_zero
#print axioms zero_compact_form
end PencilMoves

namespace LocalBook.Three
variable (h : Three Q e f i)
include h

theorem hermitian (hp : Pairing Q e f x y z) (cz : Conjugate Q e f z w) :
    Pairing Q e f y x w := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨a,b,c,d,u,v,j,k,hx,hy,cu,cv,mu,mv,sum⟩ := hp
  obtain ⟨_,ca⟩ := p.conjugate_exists r hx.1
  obtain ⟨_,cb⟩ := p.conjugate_exists r hx.2.1
  obtain ⟨_,cj⟩ := p.conjugate_exists r (PencilMoves.product_axis mu)
  obtain ⟨_,ck⟩ := p.conjugate_exists r (PencilMoves.product_axis mv)
  have uc := p.conj_involutive r pr h.no_box cu
  have vc := p.conj_involutive r pr h.no_box cv
  exact ⟨_,_,_,_,_,_,_,_,hy,hx,ca,cb,h.drawing_comm ((p.conj_times r ca uc cj).mp mu),
    h.drawing_comm ((p.conj_times r cb vc ck).mp mv),(p.conj_plus r cj ck cz).mp sum⟩

theorem signed_hermitian (hp : SignedForm Q e f s x y z) (cz : Conjugate Q e f z w) :
    SignedForm Q e f s y x w := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨a,ha,hs⟩ := hp
  have ra : Radial Q e a := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,sum⟩ := ha; exact sum.1
  obtain ⟨_,c⟩ := p.conjugate_exists r ra
  refine ⟨_,h.hermitian ha c,?_⟩
  cases s
  · exact (p.conj_plus r c cz (p.conj_unit r)).mp hs
  · exact (p.conj_plus r (p.conj_unit r) c cz).mp hs

theorem fixed_form (hz : SignedForm Q e f s x x z) : Conjugate Q e f z z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,c⟩ := p.conjugate_exists r (PencilMoves.signed_axis hz)
  exact p.form_unique r pr (h.signed_hermitian hz c) hz ▸ c

theorem fixed_norm (c : Conjugate Q e f x y) (m : Times Q e f x y z) :
    Conjugate Q e f z z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,cz⟩ := p.conjugate_exists r (PencilMoves.product_axis m)
  have prod := (p.conj_times r c (p.conj_involutive r pr h.no_box c) cz).mp m
  exact (p.full_rays r pr).single prod (h.drawing_comm m) ▸ cz

theorem normalized (m : Metric Q e f s x y q t) :
    Conjugate Q e f q q ∧ Conjugate Q e f t t ∧ Plus Q e f q t e := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  have sum := p.metric_complement r m
  obtain ⟨_,⟨_,ha,_,hb,mul⟩,_,inv,_,_,_,c,_,prod,div,diff⟩ := m
  have cd := p.fixed_product r pr (h.fixed_form ha) (h.fixed_form hb) mul
  have ct := p.fixed_product r pr (h.fixed_norm c prod) (p.fixed_inverse r pr cd inv) div
  have rq : Radial Q e q := by obtain ⟨_,_,_,g,_⟩ := sum; exact g.1
  obtain ⟨_,cq⟩ := p.conjugate_exists r rq
  obtain ⟨_,ho⟩ := r.origin
  have eq := p.cancel ho ((p.conj_plus r ct cq (p.conj_unit r)).mp diff) diff
  exact ⟨eq ▸ cq,ct,sum⟩

#print axioms hermitian
#print axioms signed_hermitian
#print axioms fixed_form
#print axioms fixed_norm
#print axioms normalized
end LocalBook.Three
end Concise.NativeIncidenceDiagram
