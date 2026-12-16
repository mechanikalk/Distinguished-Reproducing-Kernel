import NativeCodePlane

/-! Compare actual metric readings on the finite planes. For either
sign the denominators agree, so the domains agree. The two readings
have common scalar descriptions wherever they are defined. The compact
case has readings on every finite pair. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Inverse Difference Opposite Conjugate Pairing)
open PencilMoves (zero_axis product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z w u v : X} {a b c p q r s l t : Y}

variable {sign : Bool}
variable (h : Three Q e f i) (k : Three R a b c)
include h k

theorem Common.difference (g : Common Q e f i R a b c x p)
    (d : Common Q e f i R a b c y q)
    (left : Difference Q e f x y z) (right : Difference R a b p q r) :
    Common Q e f i R a b c z r := by
  obtain ⟨_,m,t,_,_⟩ := k.ground
  obtain ⟨_,ho⟩ := t.origin
  obtain ⟨_,w⟩ := Common.total h k (h.drawn_difference (g.drawn h) (d.drawn h) left)
  exact m.cancel ho (d.sum_image h k w g left) right ▸ w

theorem Common.inverse (g : Common Q e f i R a b c x p)
    (left : Inverse Q e f x y) (right : Inverse R a b p q) :
    Common Q e f i R a b c y q := by
  obtain ⟨A,t⟩ := g.drawn h
  exact Common.of_draw h k (t:=.inv A) ⟨_,t,left⟩ ⟨_,g.draw h k t,right⟩

namespace CommonPoint

theorem signed (gx : CommonPoint Q e f i R a b c x p)
    (gy : CommonPoint Q e f i R a b c y q)
    (left : SignedForm Q e f sign x y z) (right : SignedForm R a b sign p q r) :
    Common Q e f i R a b c z r := by
  obtain ⟨_,pair,op⟩ := left
  obtain ⟨_,other,more⟩ := right
  have match' := gx.pair h k gy pair other
  cases sign with
  | false => exact (Common.unit h k).difference h k match' op more
  | true => exact (Common.unit h k).plus h k match' op more

theorem denominator (gx : CommonPoint Q e f i R a b c x p)
    (gy : CommonPoint Q e f i R a b c y q)
    (left : Denominator Q e f sign x y z) (right : Denominator R a b sign p q r) :
    Common Q e f i R a b c z r := by
  obtain ⟨_,xx,_,yy,m⟩ := left
  obtain ⟨_,pp,_,qq,n⟩ := right
  exact (gx.signed h k gx xx pp).times h k (gy.signed h k gy yy qq) m n

theorem domain (gx : CommonPoint Q e f i R a b c x p)
    (gy : CommonPoint Q e f i R a b c y q) (sign : Bool) :
    MetricDomain Q e f sign x y ↔ MetricDomain R a b sign p q := by
  constructor
  · rintro ⟨_,d,hn⟩
    obtain ⟨_,m,t,s,_⟩ := k.ground
    obtain ⟨_,d'⟩ := m.denominator_exists t s sign p q
    exact ⟨_,d',fun ho => hn (((gx.denominator h k gy d d').origin h k).mpr ho)⟩
  · rintro ⟨_,d,hn⟩
    obtain ⟨_,m,t,s,_⟩ := h.ground
    obtain ⟨_,d'⟩ := m.denominator_exists t s sign x y
    exact ⟨_,d',fun ho => hn (((gx.denominator h k gy d' d).origin h k).mp ho)⟩

theorem metric (gx : CommonPoint Q e f i R a b c x p)
    (gy : CommonPoint Q e f i R a b c y q)
    (left : Metric Q e f sign x y u v) (right : Metric R a b sign p q r s) :
    Common Q e f i R a b c u r ∧ Common Q e f i R a b c v s := by
  obtain ⟨_,den,_,inv,_,form,_,conj,_,norm,prod,diff⟩ := left
  obtain ⟨_,den',_,inv',_,form',_,conj',_,norm',prod',diff'⟩ := right
  have recip := (gx.denominator h k gy den den').inverse h k inv inv'
  have value := gx.signed h k gy form form'
  have square := value.times h k (value.star h k conj conj') norm norm'
  have spr := square.times h k recip prod prod'
  exact ⟨(Common.unit h k).difference h k spr diff diff',spr⟩

theorem transport (gx : CommonPoint Q e f i R a b c x p)
    (gy : CommonPoint Q e f i R a b c y q) (left : Metric Q e f sign x y u v) :
    ∃ r s, Metric R a b sign p q r s ∧
      Common Q e f i R a b c u r ∧ Common Q e f i R a b c v s := by
  obtain ⟨_,m,d,j,_⟩ := h.ground
  obtain ⟨_,n,t,l,_⟩ := k.ground
  have src := (m.metric_iff d j sign x y).mpr ⟨_,_,left⟩
  obtain ⟨_,_,right⟩ := (n.metric_iff t l sign p q).mp ((gx.domain h k gy sign).mp src)
  exact ⟨_,_,right,gx.metric h k gy left right⟩

theorem quadrance (gx : CommonPoint Q e f i R a b c x p)
    (gy : CommonPoint Q e f i R a b c y q) (gu : Common Q e f i R a b c u r)
    (sign : Bool) : Quadrance Q e f sign x y u ↔ Quadrance R a b sign p q r := by
  constructor
  · rintro ⟨_,read⟩
    obtain ⟨_,_,other,g,_⟩ := gx.transport h k gy read
    exact ⟨_,(g.eq gu h k).mp rfl ▸ other⟩
  · rintro ⟨_,read⟩
    obtain ⟨_,_,other,g,_⟩ := gx.flip.transport k h gy.flip read
    exact ⟨_,(g.eq gu.flip k h).mp rfl ▸ other⟩

theorem spread (gx : CommonPoint Q e f i R a b c x p)
    (gy : CommonPoint Q e f i R a b c y q) (gv : Common Q e f i R a b c v s)
    (sign : Bool) : Spread Q e f sign x y v ↔ Spread R a b sign p q s := by
  constructor
  · rintro ⟨_,read⟩
    obtain ⟨_,_,other,_,g⟩ := gx.transport h k gy read
    exact ⟨_,(g.eq gv h k).mp rfl ▸ other⟩
  · rintro ⟨_,read⟩
    obtain ⟨_,_,other,_,g⟩ := gx.flip.transport k h gy.flip read
    exact ⟨_,(g.eq gv.flip k h).mp rfl ▸ other⟩

theorem compact (gx : CommonPoint Q e f i R a b c x p)
    (gy : CommonPoint Q e f i R a b c y q) :
    ∃ u v r s, Metric Q e f true x y u v ∧ Metric R a b true p q r s ∧
      Common Q e f i R a b c u r ∧ Common Q e f i R a b c v s := by
  obtain ⟨_,m,d,j,_⟩ := h.ground
  obtain ⟨_,_,left⟩ := (m.metric_iff d j true x y).mp
    (h.drawn_compact (gx.drawn h) (gy.drawn h))
  obtain ⟨_,_,right,match'⟩ := gx.transport h k gy left
  exact ⟨_,_,_,_,left,right,match'⟩

#print axioms Common.difference
#print axioms Common.inverse
#print axioms signed
#print axioms denominator
#print axioms domain
#print axioms metric
#print axioms transport
#print axioms quadrance
#print axioms spread
#print axioms compact
end CommonPoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile
