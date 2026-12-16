import CrossForm

/- Reversing the input pair conjugates the signed form. The product
   of the two readings of the form is the spread times the nonzero
   diagonal product. The quadrance completes the spread to one. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
open NativeIncidenceDiagram (Denominator MetricDomain Metric Quadrance Spread)

def CrossDenominator (Q : X → X → Prop) (e f : X) (sign : Bool) (x y d : X) :=
  ∃ a, CrossForm Q e f sign x x a ∧
    ∃ b, CrossForm Q e f sign y y b ∧ CrossMul Q e f a b d

def CrossDomain (Q : X → X → Prop) (e f : X) (sign : Bool) (x y : X) :=
  ∃ d, CrossDenominator Q e f sign x y d ∧ ¬ Origin Q d

def CrossMetric (Q : X → X → Prop) (e f : X) (sign : Bool) (x y q t : X) :=
  ∃ d, CrossDenominator Q e f sign x y d ∧ ¬ Origin Q d ∧
    ∃ a b c, CrossForm Q e f sign x y a ∧ CrossForm Q e f sign y x b ∧
      CrossMul Q e f a b c ∧ CrossMul Q e f t d c ∧ CrossAdd Q e f t q e

def CrossQuadrance (Q : X → X → Prop) (e f : X) (sign : Bool) (x y q : X) :=
  ∃ t, CrossMetric Q e f sign x y q t

def CrossSpread (Q : X → X → Prop) (e f : X) (sign : Bool) (x y t : X) :=
  ∃ q, CrossMetric Q e f sign x y q t

theorem cross_denominator_iff (h : Three Q e f i) (sw : Sweep Q e) {sign : Bool} :
    CrossDenominator Q e f sign x y z ↔ Denominator Q e f sign x y z :=
  exists_congr fun _ => and_congr (cross_form_iff h sw)
    (exists_congr fun _ => and_congr (cross_form_iff h sw) (cross_mul_iff h sw))

theorem cross_domain_iff (h : Three Q e f i) (sw : Sweep Q e) {sign : Bool} :
    CrossDomain Q e f sign x y ↔ MetricDomain Q e f sign x y :=
  exists_congr fun _ => and_congr (cross_denominator_iff h sw) Iff.rfl

theorem cross_metric_iff (h : Three Q e f i) (sw : Sweep Q e) {sign : Bool} :
    CrossMetric Q e f sign x y u v ↔ Metric Q e f sign x y u v := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  have panel := panel_of_three h
  constructor
  · rintro ⟨d,den,nd,a,b,c,xy,yx,ab,vd,sum⟩
    have form := (cross_form_iff h sw).mp xy
    obtain ⟨_,star⟩ := p.conjugate_exists r (signed_axis form)
    obtain rfl := p.form_unique r pr (panel.signed_hermitian form star) ((cross_form_iff h sw).mp yx)
    have prod := vd.sound h
    obtain ⟨rv,rd⟩ := product_axes prod
    obtain ⟨_,ri,_,inv,_⟩ := p.right_inverse r pr rd nd
    obtain ⟨_,div⟩ := p.product_exists r pr (product_axis prod) ri
    have eq := p.mul_assoc r pr h.no_box prod inv div (p.times_one r rv)
    exact ⟨d,(cross_denominator_iff h sw).mp den,_,inv,_,form,_,star,c,ab.sound h,
      eq ▸ div,sum.sound h⟩
  rintro ⟨d,den,_,inv,a,form,b,star,c,ab,div,sum⟩
  have nd := (p.factors_nonzero r pr inv (p.unit_from_reflection r)).1
  obtain ⟨_,prod⟩ := p.product_exists r pr (product_axis div) (product_axes inv).1
  have eq := p.mul_assoc r pr h.no_box div (h.drawing_comm inv) prod (p.times_one r (product_axis ab))
  exact ⟨d,(cross_denominator_iff h sw).mpr den,nd,a,b,c,(cross_form_iff h sw).mpr form,
    (cross_form_iff h sw).mpr (panel.signed_hermitian form star),(cross_mul_iff h sw).mpr ab,
    (cross_mul_iff h sw).mpr (eq ▸ prod),(cross_add_iff h sw).mpr sum⟩

theorem cross_quadrance_iff (h : Three Q e f i) (sw : Sweep Q e) {sign : Bool} :
    CrossQuadrance Q e f sign x y z ↔ Quadrance Q e f sign x y z :=
  exists_congr fun _ => cross_metric_iff h sw

theorem cross_spread_iff (h : Three Q e f i) (sw : Sweep Q e) {sign : Bool} :
    CrossSpread Q e f sign x y z ↔ Spread Q e f sign x y z :=
  exists_congr fun _ => cross_metric_iff h sw

theorem cross_reading_domains (h : Three Q e f i) (sw : Sweep Q e) {sign : Bool} :
    (CrossDomain Q e f sign x y ↔ ∃ q, CrossQuadrance Q e f sign x y q) ∧
    (CrossDomain Q e f sign x y ↔ ∃ t, CrossSpread Q e f sign x y t) := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  exact ⟨(cross_domain_iff h sw).trans ((p.quadrance_iff r pr sign x y).trans
      (exists_congr fun _ => (cross_quadrance_iff h sw).symm)),
    (cross_domain_iff h sw).trans ((p.spread_iff r pr sign x y).trans
      (exists_congr fun _ => (cross_spread_iff h sw).symm))⟩

theorem cross_metric_unique (h : Three Q e f i) (sw : Sweep Q e) {sign : Bool}
    (a : CrossMetric Q e f sign x y u v) (b : CrossMetric Q e f sign x y w t) :
    u=w ∧ v=t := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  exact p.metric_unique r pr ((cross_metric_iff h sw).mp a) ((cross_metric_iff h sw).mp b)

#print axioms CrossDenominator
#print axioms CrossDomain
#print axioms CrossMetric
#print axioms CrossQuadrance
#print axioms CrossSpread
#print axioms cross_denominator_iff
#print axioms cross_domain_iff
#print axioms cross_metric_iff
#print axioms cross_quadrance_iff
#print axioms cross_spread_iff
#print axioms cross_reading_domains
#print axioms cross_metric_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
