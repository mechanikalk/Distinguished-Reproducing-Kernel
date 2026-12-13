import NativeSeedArithmeticBase

/-! The same incidence tests determine the pairing and both normalized
readings, on the exact domain where their denominator has an inverse.
Both signs have symmetry. The first mark is on the negative boundary. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel
open NativeIncidencePlane (Origin Radial Plus Times Conjugate Pairing)
open PencilMoves (gram_axis zero_axis)
open Projective (form denom domain metric quadrance spread)
variable {X : Type} {Q : X → X → Prop} {e f i x y z q t w : X} {s : Bool}
variable (h : ReciprocalPanel Q e f i)
include h

theorem pairing_iff (x y z : X) : ProjectivePairing Q e x y z ↔ Pairing Q e f x y z := by
  constructor
  · rintro ⟨rz,test⟩
    obtain ⟨_,p,r,pr⟩ := h.toPanel
    obtain ⟨_,ho⟩ := r.origin
    obtain ⟨u,pair⟩ := p.pairing_exists r pr x y
    have eq : u=z := by
      apply p.grid.strip_eq _ rz ho (p.on_axis (gram_axis pair) ho)
      intro s rs
      obtain ⟨v,m,_⟩ := h.probe_multiple y rs
      exact (test s v ((h.incidence.projective_scale h.movements _ _ _).mpr m)).trans (h.probe_test m pair).symm
    exact eq ▸ pair
  · exact fun pair => ⟨gram_axis pair,fun _ _ m => h.probe_test ((h.incidence.projective_scale h.movements _ _ _).mp m) pair⟩

theorem form_iff (s : Bool) (x y z : X) : form Q e s x y z ↔ SignedForm Q e f s x y z := by
  refine exists_congr fun a => and_congr (h.pairing_iff x y a) ?_
  cases s
  · exact h.minus_iff e a z
  · exact h.plus_iff e a z

theorem denom_iff (s : Bool) (x y z : X) : denom Q e s x y z ↔ Denominator Q e f s x y z :=
  exists_congr fun a => and_congr (h.form_iff s x x a)
    (exists_congr fun b => and_congr (h.form_iff s y y b) (h.times_iff a b z))

theorem domain_iff (s : Bool) (x y : X) : domain Q e s x y ↔ MetricDomain Q e f s x y :=
  exists_congr fun d => and_congr (h.denom_iff s x y d) Iff.rfl

theorem metric_iff (s : Bool) (x y q t : X) : metric Q e s x y q t ↔ Metric Q e f s x y q t :=
  exists_congr fun d => and_congr (h.denom_iff s x y d)
    (exists_congr fun r => and_congr (h.inverse_iff d r)
    (exists_congr fun u => and_congr (h.form_iff s x y u)
    (exists_congr fun v => and_congr (h.star_iff u v)
    (exists_congr fun c => and_congr (h.times_iff u v c)
      (and_congr (h.times_iff c r t) (h.minus_iff e t q))))))

theorem quadrance_iff (s : Bool) (x y q : X) : quadrance Q e s x y q ↔ Quadrance Q e f s x y q :=
  exists_congr fun t => h.metric_iff s x y q t

theorem spread_iff (s : Bool) (x y t : X) : spread Q e s x y t ↔ Spread Q e f s x y t :=
  exists_congr fun q => h.metric_iff s x y q t

theorem signed_hermitian (hp : SignedForm Q e f s x y z) (cz : Conjugate Q e f z w) :
    SignedForm Q e f s y x w := by
  obtain ⟨_,p,r,_⟩ := h.toPanel
  obtain ⟨a,ha,hs⟩ := hp
  have ra : Radial Q e a := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,sum⟩ := ha; exact sum.1
  obtain ⟨_,c⟩ := p.conjugate_exists r ra
  refine ⟨_,h.hermitian ha c,?_⟩
  cases s
  · exact (p.conj_plus r c cz (p.conj_unit r)).mp hs
  · exact (p.conj_plus r (p.conj_unit r) c cz).mp hs

theorem fixed_form (hz : SignedForm Q e f s x x z) : Conjugate Q e f z z := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,c⟩ := p.conjugate_exists r (PencilMoves.signed_axis hz)
  exact p.form_unique r pr (h.signed_hermitian hz c) hz ▸ c

theorem fixed_norm (c : Conjugate Q e f x y) (m : Times Q e f x y z) :
    Conjugate Q e f z z := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,cz⟩ := p.conjugate_exists r (PencilMoves.product_axis m)
  have prod := (p.conj_times r c (p.conj_involutive r pr h.no_box c) cz).mp m
  exact (p.full_rays r pr).single prod (h.drawing_comm m) ▸ cz

theorem normalized (m : Metric Q e f s x y q t) :
    Conjugate Q e f q q ∧ Conjugate Q e f t t ∧ Plus Q e f q t e := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  have sum := p.metric_complement r m
  obtain ⟨_,⟨_,ha,_,hb,mul⟩,_,inv,_,_,_,c,_,prod,div,diff⟩ := m
  have cd := p.fixed_product r pr (h.fixed_form ha) (h.fixed_form hb) mul
  have ct := p.fixed_product r pr (h.fixed_norm c prod) (p.fixed_inverse r pr cd inv) div
  have rq : Radial Q e q := by obtain ⟨_,_,_,g,_⟩ := sum; exact g.1
  obtain ⟨_,cq⟩ := p.conjugate_exists r rq
  obtain ⟨_,ho⟩ := r.origin
  have eq := p.cancel ho ((p.conj_plus r ct cq (p.conj_unit r)).mp diff) diff
  exact ⟨eq ▸ cq,ct,sum⟩

theorem incident (x y t : X) (s : Spread Q e f true x y t) : Origin Q t ↔ Q x y := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,m⟩ := s
  obtain ⟨_,hp⟩ := p.pairing_exists r pr x y
  exact (p.spread_zero r pr m).trans
    ((p.zero_compact_form r pr hp).trans (h.toPanel.edge hp).symm)

theorem reverse_denominator (d : Denominator Q e f s x y z) :
    Denominator Q e f s y x z := by
  obtain ⟨_,a,_,b,m⟩ := d
  exact ⟨_,b,_,a,h.drawing_comm m⟩

theorem reverse_metric (g : Metric Q e f s x y q t) : Metric Q e f s y x q t := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,d,_,inv,_,a,_,c,_,m,l,k⟩ := g
  exact ⟨_,h.reverse_denominator d,_,inv,_,h.signed_hermitian a c,_,
    p.conj_involutive r pr h.no_box c,_,h.drawing_comm m,l,k⟩

theorem negative_spread (g : Spread Q e f false x y t) :
    Origin Q t ↔ Pairing Q e f x y e := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,m⟩ := g
  apply (p.spread_zero r pr m).trans
  constructor
  · rintro ⟨_,⟨a,ha,diff⟩,ho⟩
    change Plus Q e f a _ e at diff
    have ra := ((p.vertical ho).mpr diff).axes.1
    exact p.single ho (p.plus_zero ra ho) diff ▸ ha
  · intro hp
    obtain ⟨_,ho⟩ := r.origin
    exact ⟨_,⟨e,hp,p.plus_zero (.inl rfl) ho⟩,ho⟩

theorem mixed_metric : SignedMetricLaws Q e f := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  refine ⟨?_,?_,p.boundary r pr,p.metric_iff r pr,?_,fun _ _ _ _ _ => h.normalized,
    h.incident,fun _ _ _ => h.negative_spread,?_,fun _ _ _ _ _ =>
      ⟨h.reverse_metric,h.reverse_metric⟩,?_,?_⟩
  · intro a b
    obtain ⟨j,hj⟩ := p.pairing_exists r pr a b
    exact ⟨j,hj,fun _ hk => p.pairing_unique r pr hk hj⟩
  · intro a ha
    constructor
    · intro hn
      obtain ⟨_,_,_,b,c,d⟩ := p.two_sided_inverse r pr h.no_box ha hn
      exact ⟨_,b,b,c,fun _ hw => d _ (.inl hw)⟩
    · rintro ⟨_,_,b,_⟩
      exact (p.factors_nonzero r pr b (p.unit_from_reflection r)).1
  · intro sign a b u v m
    exact ⟨fun _ => ⟨fun ⟨_,k⟩ => (p.metric_unique r pr k m).1,fun eq => eq.symm ▸
        (show Quadrance Q e f sign a b u from ⟨_,m⟩)⟩,
      fun _ => ⟨fun ⟨_,k⟩ => (p.metric_unique r pr k m).2,fun eq => eq.symm ▸
        (show Spread Q e f sign a b v from ⟨_,m⟩)⟩⟩
  · intro sign a b
    constructor <;> rintro ⟨j,d,n⟩ <;> exact ⟨j,h.reverse_denominator d,n⟩
  · intro sign a b u
    constructor <;> rintro ⟨_,g⟩ <;> exact ⟨_,h.reverse_metric g⟩
  · intro sign a b v
    constructor <;> rintro ⟨_,g⟩ <;> exact ⟨_,h.reverse_metric g⟩

theorem measurements : Projective.Measurements Q e := by
  have m := h.mixed_metric
  constructor
  · intro x y
    obtain ⟨z,p,one⟩ := m.pairing x y
    exact ⟨z,(h.pairing_iff _ _ _).mpr p,
      fun _ g => one _ ((h.pairing_iff _ _ _).mp g)⟩
  · exact fun y d => m.boundary y ((h.domain_iff _ _ _).mp d)
  · exact fun s x y => (h.domain_iff _ _ _).trans ((m.domain s x y).trans
      (exists_congr fun q => exists_congr fun t => (h.metric_iff s x y q t).symm))
  · intro s x y q t g
    obtain ⟨a,b⟩ := m.unique s x y q t ((h.metric_iff _ _ _ _ _).mp g)
    exact ⟨fun z => (h.quadrance_iff _ _ _ _).trans (a z),
      fun z => (h.spread_iff _ _ _ _).trans (b z)⟩
  · intro s x y q t g
    obtain ⟨a,b,c⟩ := m.normalized s x y q t ((h.metric_iff _ _ _ _ _).mp g)
    exact ⟨(h.star_iff _ _).mpr a,(h.star_iff _ _).mpr b,(h.plus_iff _ _ _).mpr c⟩
  · exact fun s x y q t => (h.metric_iff _ _ _ _ _).trans
      ((m.metric_symm s x y q t).trans (h.metric_iff _ _ _ _ _).symm)
  · exact fun x y t g => m.incident x y t ((h.spread_iff _ _ _ _).mp g)
  · exact fun x y t g => (m.pole x y t ((h.spread_iff _ _ _ _).mp g)).trans
      (h.pairing_iff _ _ _).symm

#print axioms pairing_iff
#print axioms form_iff
#print axioms denom_iff
#print axioms domain_iff
#print axioms metric_iff
#print axioms quadrance_iff
#print axioms spread_iff
#print axioms signed_hermitian
#print axioms fixed_form
#print axioms fixed_norm
#print axioms normalized
#print axioms incident
#print axioms reverse_denominator
#print axioms reverse_metric
#print axioms negative_spread
#print axioms mixed_metric
#print axioms measurements
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.ReciprocalPanel

