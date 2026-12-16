import NativePolarLawSolution

/-! The denominator chooses the domain for either sign. Swapping the
endpoints conjugates the signed form and leaves both readings unchanged.
The normalizing product gives an exact test for zero quadrance. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Inverse Times Plus Conjugate Pairing)
variable {X : Type} {Q : X → X → Prop} {e f i x y z q t u v w : X} {s : Bool}

structure SignedMetricLaws (Q : X → X → Prop) (e f : X) : Prop where
  pairing : ∀ x y, ∃ z, Pairing Q e f x y z ∧ ∀ w, Pairing Q e f x y w → w=z
  inverse : ∀ x, Radial Q e x → (¬ Origin Q x ↔
    ∃ y, Inverse Q e f x y ∧ Times Q e f x y e ∧ Times Q e f y x e ∧
      ∀ z, Inverse Q e f x z → z=y)
  boundary : ∀ y, ¬ MetricDomain Q e f false e y
  domain : ∀ sign x y, MetricDomain Q e f sign x y ↔ ∃ q t, Metric Q e f sign x y q t
  unique : ∀ sign x y q t, Metric Q e f sign x y q t →
    (∀ z, Quadrance Q e f sign x y z ↔ z=q) ∧ (∀ z, Spread Q e f sign x y z ↔ z=t)
  normalized : ∀ sign x y q t, Metric Q e f sign x y q t →
    Conjugate Q e f q q ∧ Conjugate Q e f t t ∧ Plus Q e f q t e
  incident : ∀ x y t, Spread Q e f true x y t → (Origin Q t ↔ Q x y)
  pole : ∀ x y t, Spread Q e f false x y t → (Origin Q t ↔ Pairing Q e f x y e)
  domain_symm : ∀ s x y, MetricDomain Q e f s x y ↔ MetricDomain Q e f s y x
  metric_symm : ∀ s x y q t, Metric Q e f s x y q t ↔ Metric Q e f s y x q t
  quadrance_symm : ∀ s x y q, Quadrance Q e f s x y q ↔ Quadrance Q e f s y x q
  spread_symm : ∀ s x y t, Spread Q e f s x y t ↔ Spread Q e f s y x t

theorem SignedMetricLaws.complete (h : SignedMetricLaws Q e f)
    (anisotropy : ∀ x z, Pairing Q e f x x z → (Origin Q z ↔ Origin Q x))
    (compact : ∀ x y, MetricDomain Q e f true x y)
    (separates : ∀ x y q, Quadrance Q e f true x y q → (Origin Q q ↔ x=y)) :
    MetricLaws Q e f :=
  ⟨h.pairing,anisotropy,h.inverse,compact,h.boundary,h.domain,h.unique,h.normalized,
    separates,h.incident⟩

namespace LocalBook.Three
variable (h : Three Q e f i)
include h

theorem reverse_denominator (d : Denominator Q e f s x y z) :
    Denominator Q e f s y x z := by
  obtain ⟨_,a,_,b,m⟩ := d
  exact ⟨_,b,_,a,h.drawing_comm m⟩

theorem reverse_metric (g : Metric Q e f s x y q t) : Metric Q e f s y x q t := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,d,_,inv,_,a,_,c,_,m,l,k⟩ := g
  exact ⟨_,h.reverse_denominator d,_,inv,_,h.signed_hermitian a c,_,
    p.conj_involutive r pr h.no_box c,_,h.drawing_comm m,l,k⟩

theorem negative_spread (g : Spread Q e f false x y t) :
    Origin Q t ↔ Pairing Q e f x y e := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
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
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  refine ⟨?_,?_,p.boundary r pr,p.metric_iff r pr,?_,fun _ _ _ _ _ => h.normalized,
    h.incident,fun _ _ _ => h.negative_spread,?_,fun _ _ _ _ _ =>
      ⟨h.reverse_metric,h.reverse_metric⟩,?_,?_⟩
  · intro a b
    obtain ⟨j,hj⟩ := p.pairing_exists r pr a b
    exact ⟨j,hj,fun _ hk => p.pairing_unique r pr hk hj⟩
  · intro a ha
    constructor
    · intro hn
      obtain ⟨_,_,_,b,c,d,_⟩ := (h.inverse a ha).mp hn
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

theorem spread_unit (g : Metric Q e f s x y q t) : Origin Q q ↔ t=e := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,_,_,_,_,_,_,_,_,_,m,diff⟩ := g
  constructor
  · intro ho
    exact p.single ho (p.plus_zero (PencilMoves.product_axis m) ho) diff
  · rintro rfl
    obtain ⟨_,ho⟩ := r.origin
    exact p.cancel ho (p.plus_zero (.inl rfl) ho) diff ▸ ho

theorem gram_equal (d : Denominator Q e f s x y z) (a : SignedForm Q e f s x y u)
    (c : Conjugate Q e f u v) (m : Times Q e f u v w) (g : Quadrance Q e f s x y q) :
    Origin Q q ↔ w=z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,g⟩ := g
  apply (h.spread_unit g).trans
  obtain ⟨_,d',_,inv,_,a',_,c',_,m',k,_⟩ := g
  obtain rfl := p.denominator_unique r pr d d'
  obtain rfl := p.form_unique r pr a a'
  obtain rfl := r.functional p.grid r.origin p.make c c'
  obtain rfl := (p.full_rays r pr).single m m'
  constructor
  · rintro rfl
    exact p.right_cancel r pr h.no_box
      (p.factors_nonzero r pr inv (p.unit_from_reflection r)).2 k inv
  · rintro rfl
    exact (p.full_rays r pr).single k inv

theorem zero_diagonal (hq : Quadrance Q e f s x x q) : Origin Q q := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,a⟩ := p.signed_exists r pr s x x
  have c := h.fixed_form a
  obtain ⟨_,m⟩ := p.product_exists r pr c.1 c.1
  exact (h.gram_equal ⟨_,a,_,a,m⟩ a c m hq).mpr rfl

theorem zero_of_agreement (hq : Quadrance Q e f s x y q) (eq : ¬ x≠y) :
    Origin Q q := by
  intro k hk
  apply eq
  intro he
  exact h.zero_diagonal (he.symm ▸ hq) k hk

theorem zero_of_row (hq : Quadrance Q e f s x y q) (eq : SameRow Q x y) :
    Origin Q q := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,_,hx⟩ := p.grid.cover x
  obtain ⟨_,_,hy⟩ := p.grid.cover y
  obtain ⟨rfl,rfl⟩ := (p.row_labels r pr h.no_box hx hy).mp eq
  exact h.zero_of_agreement hq (p.grid_not_distinct r pr h.no_box hx hy)

theorem stable_of_metric (g : MetricLaws Q e f) : StableEquality X := by
  intro a b hn
  obtain ⟨u,v,m⟩ := (g.domain true a b).mp (g.compact a b)
  have q : Quadrance Q e f true a b u := ⟨v,m⟩
  exact (g.separates a b u q).mp (h.zero_of_agreement q hn)

#print axioms SignedMetricLaws
#print axioms SignedMetricLaws.complete
#print axioms reverse_denominator
#print axioms reverse_metric
#print axioms negative_spread
#print axioms mixed_metric
#print axioms spread_unit
#print axioms gram_equal
#print axioms zero_diagonal
#print axioms zero_of_agreement
#print axioms zero_of_row
#print axioms stable_of_metric
end LocalBook.Three
end Concise.NativeIncidenceDiagram
