import NativePolarReconstruction
import NativePolarTranslations

/-! Quadrance and point-line spread as graphs in incidence alone.
The actual inverse of the product of the two diagonal entries is
required, so the normalized readouts are undefined at a null diagonal. -/
set_option genInjectivity false
set_option maxHeartbeats 2300000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Pairing Origin Radial Inverse Times Plus Difference Conjugate)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}

def SignedForm (Q : X → X → Prop) (e f : X) (sign : Bool) (x y a : X) :=
  ∃ b, Pairing Q e f x y b ∧
    (if sign then Plus Q e f e b a else Difference Q e f e b a)

def Denominator (Q : X → X → Prop) (e f : X) (sign : Bool) (x y d : X) :=
  ∃ a, SignedForm Q e f sign x x a ∧
    ∃ b, SignedForm Q e f sign y y b ∧ Times Q e f a b d

def MetricDomain (Q : X → X → Prop) (e f : X) (sign : Bool) (x y : X) :=
  ∃ d, Denominator Q e f sign x y d ∧ ¬ Origin Q d

def Metric (Q : X → X → Prop) (e f : X) (sign : Bool) (x y q t : X) :=
  ∃ d, Denominator Q e f sign x y d ∧ ∃ r, Inverse Q e f d r ∧
    ∃ a, SignedForm Q e f sign x y a ∧ ∃ b, Conjugate Q e f a b ∧
    ∃ c, Times Q e f a b c ∧ Times Q e f c r t ∧ Difference Q e f e t q

def Quadrance (Q : X → X → Prop) (e f : X) (sign : Bool) (x y q : X) :=
  ∃ t, Metric Q e f sign x y q t

def Spread (Q : X → X → Prop) (e f : X) (sign : Bool) (x y t : X) :=
  ∃ q, Metric Q e f sign x y q t

namespace Relabel
variable (r : Relabel Q R) (e f : X) (sign : Bool)
include r

private theorem witness_iff {A : X → Prop} {B : Y → Prop}
    (h : ∀ x, A x ↔ B (r.send x)) : (∃ x, A x) ↔ (∃ y, B y) := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(h x).mp hx⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := r.onto y
    exact ⟨_,(h x).mpr hy⟩

theorem signedForm (x y z : X) :
    SignedForm Q e f sign x y z ↔
      SignedForm R (r.send e) (r.send f) sign (r.send x) (r.send y) (r.send z) := by
  apply r.witness_iff
  intro b
  refine and_congr (r.pairing e f x y b) ?_
  cases sign
  · exact r.difference e f e b z
  · exact r.plus e f e b z

theorem denominator (x y d : X) :
    Denominator Q e f sign x y d ↔
      Denominator R (r.send e) (r.send f) sign (r.send x) (r.send y) (r.send d) := by
  apply r.witness_iff
  intro a
  refine and_congr (r.signedForm e f sign x x a) ?_
  apply r.witness_iff
  exact fun b => and_congr (r.signedForm e f sign y y b) (r.times e f a b d)

theorem metricDomain (x y : X) :
    MetricDomain Q e f sign x y ↔ MetricDomain R (r.send e) (r.send f) sign (r.send x) (r.send y) := by
  apply r.witness_iff
  exact fun d => and_congr (r.denominator e f sign x y d) (not_congr (r.origin d))

theorem metric (x y q t : X) :
    Metric Q e f sign x y q t ↔
      Metric R (r.send e) (r.send f) sign (r.send x) (r.send y) (r.send q) (r.send t) := by
  apply r.witness_iff
  intro d
  refine and_congr (r.denominator e f sign x y d) ?_
  apply r.witness_iff
  intro u
  refine and_congr (r.inverse e f d u) ?_
  apply r.witness_iff
  intro a
  refine and_congr (r.signedForm e f sign x y a) ?_
  apply r.witness_iff
  intro b
  refine and_congr (r.conjugate e f a b) ?_
  apply r.witness_iff
  exact fun c => and_congr (r.times e f a b c)
    (and_congr (r.times e f c u t) (r.difference e f e t q))

theorem quadrance (x y q : X) :
    Quadrance Q e f sign x y q ↔
      Quadrance R (r.send e) (r.send f) sign (r.send x) (r.send y) (r.send q) := by
  apply r.witness_iff
  exact fun t => r.metric e f sign x y q t

theorem spread (x y t : X) :
    Spread Q e f sign x y t ↔
      Spread R (r.send e) (r.send f) sign (r.send x) (r.send y) (r.send t) := by
  apply r.witness_iff
  exact fun q => r.metric e f sign x y q t

end Relabel

open NativeCompletedScalarAlgebra
open NativeCompletedQuadrance (signedHermitian affineLift PairDomain pairEta normSq quadrance
  pointLineSpread quadrance_eq_one_sub_pairEta pointLineSpread_eq_pairEta)
open NativeSelection (Chart vector)
open NativeCompletedPointGeometry (Point)
open NativeRelationSelection (orthogonal)

section Coordinates
variable (C : ChartMap Q) (sign : Bool) (x y : Point)

theorem signed_form_iff (z : X) :
    SignedForm Q C.E C.F sign (C.xy x.1 x.2) (C.xy y.1 y.2) z ↔
      z=C.axisPoint (signedHermitian sign (affineLift x) (affineLift y)) := by
  simp only [SignedForm,C.pairing,exists_eq_left]
  cases sign
  · refine (C.difference 1 _ _).trans ?_
    simp only [signedHermitian,affineLift,star_one,Bool.false_eq_true,if_false]
    rw [show (1 : Scalar)- (x.1*star y.1+x.2*star y.2)=
      1*1+(-1)*(x.1*star y.1+x.2*star y.2) by grind only]
  · refine (C.plus 1 _ _).trans ?_
    simp only [signedHermitian,affineLift,star_one,if_true]
    rw [show (1 : Scalar)+ (x.1*star y.1+x.2*star y.2)=
      1*1+1*(x.1*star y.1+x.2*star y.2) by grind only]

theorem denominator_iff (z : X) :
    Denominator Q C.E C.F sign (C.xy x.1 x.2) (C.xy y.1 y.2) z ↔
      z=C.axisPoint (signedHermitian sign (affineLift x) (affineLift x)*
        signedHermitian sign (affineLift y) (affineLift y)) := by
  simp only [Denominator,signed_form_iff C sign x x,signed_form_iff C sign y y,
    exists_eq_left,C.times]

theorem metric_domain_iff :
    MetricDomain Q C.E C.F sign (C.xy x.1 x.2) (C.xy y.1 y.2) ↔
      PairDomain sign (affineLift x) (affineLift y) := by
  simp only [MetricDomain,denominator_iff C sign x y,exists_eq_left,C.origin,C.axis_eq,
    mul_eq_zero_iff,not_or,PairDomain]

theorem metric_coordinates (q t : X) :
    Metric Q C.E C.F sign (C.xy x.1 x.2) (C.xy y.1 y.2) q t ↔
      PairDomain sign (affineLift x) (affineLift y) ∧
      q=C.axisPoint (quadrance sign (affineLift x) (affineLift y)) ∧
      t=C.axisPoint (pointLineSpread sign (affineLift x) (affineLift y)) := by
  simp only [Metric,denominator_iff C sign x y,signed_form_iff C sign x y,
    exists_eq_left,C.inverse,and_assoc,C.conjugate,C.times]
  let a := affineLift x
  let b := affineLift y
  constructor
  · rintro ⟨_,hn,rfl,ht,hq⟩
    rw [ne_eq,mul_eq_zero_iff,not_or] at hn
    have hd : PairDomain sign a b := hn
    rw [C.times] at ht
    have hs : t=C.axisPoint (pairEta sign a b) := ht
    rw [hs] at hq
    have he : q=C.axisPoint (1-pairEta sign a b) := (C.difference 1 _ _).mp hq
    rw [quadrance_eq_one_sub_pairEta _ _ _ hd,pointLineSpread_eq_pairEta _ _ _ hd]
    exact ⟨hd,he,hs⟩
  · rintro ⟨hd,hq,ht⟩
    rw [quadrance_eq_one_sub_pairEta _ _ _ hd] at hq
    rw [pointLineSpread_eq_pairEta _ _ _ hd] at ht
    refine ⟨_,NativeCompletedQuadrance.mul_ne_zero hd.1 hd.2,rfl,(C.times _ _ _).mpr ht,?_⟩
    rw [ht]
    exact (C.difference 1 _ _).mpr hq

theorem chart_metric (hx : Chart sign (vector x)) (hy : Chart sign (vector y)) :
    MetricDomain Q C.E C.F sign (C.xy x.1 x.2) (C.xy y.1 y.2) ∧
    Metric Q C.E C.F sign (C.xy x.1 x.2) (C.xy y.1 y.2)
      (C.axisPoint (quadrance sign (affineLift x) (affineLift y)))
      (C.axisPoint (pointLineSpread sign (affineLift x) (affineLift y))) := by
  have hd := NativeCompletedQuadrance.chart_domain hx hy
  exact ⟨(metric_domain_iff C sign x y).mpr hd,(metric_coordinates C sign x y _ _).mpr ⟨hd,rfl,rfl⟩⟩

theorem noncompact_spread_nonzero (hx : Chart false (vector x)) (hy : Chart false (vector y))
    (t : X) (ht : Spread Q C.E C.F false (C.xy x.1 x.2) (C.xy y.1 y.2) t) :
    ¬ Origin Q t := by
  obtain ⟨q,hq⟩ := ht
  obtain ⟨hd,_,rfl⟩ := (metric_coordinates C false x y q t).mp hq
  rw [C.origin,C.axis_eq,NativeCompletedQuadrance.pointLineSpread_zero_iff _ _ _ hd,
    NativeCompletedQuadrance.affine_pairing]
  exact NativeCompletedQuadrance.noncompact_nonpolar hx hy

end Coordinates

structure MetricLaws (Q : X → X → Prop) (e f : X) : Prop where
  pairing : ∀ x y, ∃ z, Pairing Q e f x y z ∧ ∀ w, Pairing Q e f x y w → w=z
  anisotropy : ∀ x z, Pairing Q e f x x z → (Origin Q z ↔ Origin Q x)
  inverse : ∀ x, Radial Q e x → (¬ Origin Q x ↔
    ∃ y, Inverse Q e f x y ∧ Times Q e f x y e ∧ Times Q e f y x e ∧
      ∀ z, Inverse Q e f x z → z=y)
  compact : ∀ x y, MetricDomain Q e f true x y
  boundary : ∀ y, ¬ MetricDomain Q e f false e y
  domain : ∀ sign x y, MetricDomain Q e f sign x y ↔ ∃ q t, Metric Q e f sign x y q t
  unique : ∀ sign x y q t, Metric Q e f sign x y q t →
    (∀ z, Quadrance Q e f sign x y z ↔ z=q) ∧ (∀ z, Spread Q e f sign x y z ↔ z=t)
  normalized : ∀ sign x y q t, Metric Q e f sign x y q t →
    Conjugate Q e f q q ∧ Conjugate Q e f t t ∧ Plus Q e f q t e
  separates : ∀ x y q, Quadrance Q e f true x y q → (Origin Q q ↔ x=y)
  incident : ∀ x y t, Spread Q e f true x y t → (Origin Q t ↔ Q x y)

/-- The compact affine Gram determinant is the squared norm of the
two coordinate differences and the oriented area. -/
theorem compact_gram_zero (a b c d : Scalar) :
    NativeCompletedQuadrance.gramDet2 true (affineLift (a,b)) (affineLift (c,d))=0 ↔
      a=c ∧ b=d := by
  let u := (a-c,b-d,a*d-b*c)
  have he : NativeCompletedQuadrance.gramDet2 true (affineLift (a,b)) (affineLift (c,d)) =
      signedHermitian true u u := by
    simp only [NativeCompletedQuadrance.gramDet2,affineLift,signedHermitian,u,
      if_true,star_one,NativeCompletedQuadrance.star_sub,star_mul]
    grind only
  rw [he,NativeCompletedQuadrance.compact_anisotropy]
  constructor
  · intro h
    have ha : a-c=0 := congrArg Prod.fst h
    have hb : b-d=0 := congrArg (fun p => p.2.1) h
    exact ⟨by grind only,by grind only⟩
  · rintro ⟨rfl,rfl⟩
    unfold u
    exact Prod.ext (by grind only) (Prod.ext (by grind only) (by grind only))

private theorem metric_at_chart (C : ChartMap Q) : MetricLaws Q C.E C.F := by
  refine ⟨C.pairing_unique,?_,C.inverse_laws,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x z hz
    constructor
    · intro ho
      exact ((C.anisotropy x z ho).mp hz).symm ▸ ho
    · intro hx
      obtain ⟨_,_,hu⟩ := C.pairing_unique x x
      exact ((hu _ ((C.anisotropy x x hx).mpr rfl)).trans (hu z hz).symm) ▸ hx
  · intro x y
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    obtain ⟨c,d,rfl⟩ := C.exists_xy y
    exact (chart_metric C true (a,b) (c,d) (.inl rfl) (.inl rfl)).1
  · intro y h
    obtain ⟨c,d,rfl⟩ := C.exists_xy y
    have hn := ((metric_domain_iff C false (1,0) (c,d)).mp h).1
    exact hn NativeCompletedQuadrance.noncompact_boundary
  · intro sign x y
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    obtain ⟨c,d,rfl⟩ := C.exists_xy y
    rw [metric_domain_iff C sign (a,b) (c,d)]
    constructor
    · intro hd
      exact ⟨_,_,(metric_coordinates C sign (a,b) (c,d) _ _).mpr ⟨hd,rfl,rfl⟩⟩
    · rintro ⟨q,t,h⟩
      exact ((metric_coordinates C sign (a,b) (c,d) q t).mp h).1
  · intro sign x y q t h
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    obtain ⟨c,d,rfl⟩ := C.exists_xy y
    have vals := metric_coordinates C sign (a,b) (c,d)
    obtain ⟨_,he,ht⟩ := (vals q t).mp h
    exact ⟨fun z => ⟨fun ⟨u,hz⟩ => ((vals z u).mp hz).2.1.trans he.symm,
        fun hq => ⟨t,hq.symm ▸ h⟩⟩,
      fun z => ⟨fun ⟨u,hz⟩ => ((vals u z).mp hz).2.2.trans ht.symm,fun hz => ⟨q,hz.symm ▸ h⟩⟩⟩
  · intro sign x y q t h
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    obtain ⟨c,d,rfl⟩ := C.exists_xy y
    obtain ⟨hd,rfl,rfl⟩ := (metric_coordinates C sign (a,b) (c,d) q t).mp h
    obtain ⟨hq,ht⟩ := NativeCompletedQuadrance.readouts_star sign (affineLift (a,b)) (affineLift (c,d))
    rw [C.conjugate,C.conjugate,C.plus,hq,ht,NativeCompletedQuadrance.quadrance_add_spread _ _ _ hd]
    exact ⟨rfl,rfl,rfl⟩
  · rintro x y q ⟨t,h⟩
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    obtain ⟨c,d,rfl⟩ := C.exists_xy y
    obtain ⟨hd,rfl,_⟩ := (metric_coordinates C true (a,b) (c,d) q t).mp h
    rw [C.origin,C.axis_eq,NativeCompletedQuadrance.quadrance_zero_iff _ _ _ hd,
      compact_gram_zero,C.xy_iff]
  · rintro x y t ⟨q,h⟩
    obtain ⟨a,b,rfl⟩ := C.exists_xy x
    obtain ⟨c,d,rfl⟩ := C.exists_xy y
    obtain ⟨hd,_,rfl⟩ := (metric_coordinates C true (a,b) (c,d) q t).mp h
    rw [C.origin,C.axis_eq,NativeCompletedQuadrance.pointLineSpread_zero_iff _ _ _ hd,C.incident]
    change 1*star 1+1*(a*star c+b*star d)=0 ↔ _
    rw [star_one]
    grind only

theorem polar_metric (l : Relabel (@orthogonal 2) Q) {e f : X} (h : Frame Q e f) :
    MetricLaws Q e f := by
  obtain ⟨C,rfl,rfl⟩ := chart_of_frame l h
  exact metric_at_chart C

theorem AxisData.metric {e f : X} {s : Scalar → X} (h : AxisData Q e f s)
    (p : Pencils Q e f) (hb : ¬ Box Q) : MetricLaws Q e f := by
  obtain ⟨C,rfl,rfl,_⟩ := h.reconstruct p hb
  exact metric_at_chart C

#print axioms MetricLaws
#print axioms Relabel.metric
#print axioms Relabel.quadrance
#print axioms Relabel.spread
#print axioms metric_coordinates
#print axioms polar_metric
#print axioms AxisData.metric
end Concise.NativeIncidenceDiagram
