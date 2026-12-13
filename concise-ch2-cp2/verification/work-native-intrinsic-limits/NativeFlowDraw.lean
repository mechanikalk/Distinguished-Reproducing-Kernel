import NativeFlowBase

/-! Conjugation and the squared modulus on rational codes. Clearing the
denominator once gives a drawing of the numerator. Its norm clears the
square of the denominator, so no division or reduction on codes is needed. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Numeral Plus Times Opposite Conjugate)
open PencilMoves (zero_axis product_axis)

theorem den_pos (C : GaussianCode) : 0 < den C :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

variable {X : Type} {Q : X → X → Prop}
variable {e f i x y a b d : X} {C : GaussianCode}
variable (h : Three Q e f i)
include h

private theorem neg_literal {j : Int} (g : IntegerReading Q e f j x) :
    ∃ y, IntegerReading Q e f (-j) y ∧ Opposite Q e f x y := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  cases j with
  | ofNat n =>
    cases n with
    | zero => exact ⟨x,g,x,g,p.plus_zero (zero_axis g) g⟩
    | succ m =>
      obtain ⟨o,ho⟩ := r.origin
      obtain ⟨y,neg⟩ := p.solve ho (numeral_radial (n:=m.succ) g) (zero_axis ho)
      exact ⟨y,⟨x,g,o,ho,neg⟩,o,ho,neg⟩
  | negSucc n =>
    obtain ⟨y,num,o,ho,neg⟩ := g
    exact ⟨y,num,o,ho,p.commute ho neg⟩

theorem star_draw (enc : PointEncoded Q e f i C x) (cx : Conjugate Q e f x y) :
    PointEncoded Q e f i (starCode C) y := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨a,b,d,m,s,ha,hb,hd,ib,sum,prod⟩ := (encoded_iff_multiplied h).mp enc
  obtain ⟨u,hu,o,ho,neg⟩ := neg_literal h hb
  have cb := h.signed_fixed ⟨_,hb⟩
  obtain ⟨_,bb⟩ := p.product_exists r pr cb.1 cb.1
  obtain ⟨v,cv,⟨_,hz,op⟩,_⟩ := h.imag_term cb ib bb
  have ri := term_axis h (t:=.imag) rfl
  obtain ⟨_,iu⟩ := p.product_exists r pr ri (h.signed_axis ⟨_,hu⟩)
  have add := p.left_dist r pr h.no_box neg ib iu (CodeDraw.times_zero h ri ho)
  have iv : Times Q e f i u v := p.cancel ho add (p.zero_unique hz ho ▸ op) ▸ iu
  obtain ⟨_,cs⟩ := p.conjugate_exists r sum.1
  exact encode_multiplied h ha hu hd iv
    ((p.conj_plus r (h.signed_fixed ⟨_,ha⟩) cv cs).mp sum)
    ((p.conj_times r (h.mark_conj ⟨_,hd⟩) cx cs).mp prod)

private theorem square_literal {j : Int} (g : IntegerReading Q e f j x) :
    ∃ y, Numeral Q e f (mag j * mag j) y ∧ Times Q e f x x y := by
  cases j with
  | ofNat n => exact PairReading.numeral_mul h (n:=n) (m:=n) g g
  | negSucc n =>
    obtain ⟨_,p,r,pr,_⟩ := h.ground
    have rx := h.signed_axis ⟨_,g⟩
    obtain ⟨u,num,_,ho,op⟩ := g
    obtain ⟨y,hy,uu⟩ := PairReading.numeral_mul h num num
    obtain ⟨_,ux⟩ := p.product_exists r pr (numeral_radial num) rx
    obtain ⟨_,xx⟩ := p.product_exists r pr rx rx
    have l := p.left_dist r pr h.no_box op uu ux (CodeDraw.times_zero h (numeral_radial num) ho)
    have k := p.left_dist r pr h.no_box op (h.drawing_comm ux) xx (CodeDraw.times_zero h rx ho)
    exact ⟨y,hy,p.cancel ho k (p.commute ho l) ▸ xx⟩

private theorem real_draw {u v : Nat} (pos : 0 < v)
    (num : Numeral Q e f u a) (div : Numeral Q e f v d) (prod : Times Q e f d x a) :
    PointEncoded Q e f i (Root.realCode u v) x := by
  cases v with
  | zero => exact False.elim (Nat.lt_irrefl _ pos)
  | succ k =>
    obtain ⟨_,p,r,_,_⟩ := h.ground
    obtain ⟨o,ho⟩ := r.origin
    exact encode_multiplied h (a:=a) (b:=o) num ho div
      (CodeDraw.times_zero h (term_axis h (t:=.imag) rfl) ho)
      (p.plus_zero (numeral_radial num) ho) prod

theorem norm_draw (enc : PointEncoded Q e f i C x) (n : NormGraph Q e f x a) :
    PointEncoded Q e f i (normCode C) a := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,_,_,_,_,ha,hb,hd,ib,sum,prod⟩ := (encoded_iff_multiplied h).mp enc
  obtain ⟨_,na,aa⟩ := square_literal h ha
  obtain ⟨_,nb,bb⟩ := square_literal h hb
  obtain ⟨_,num,tot⟩ := PairReading.numeral_add h na nb
  obtain ⟨_,div,dd⟩ := PairReading.numeral_mul h hd hd
  obtain ⟨_,cs,ns⟩ := h.imag_norm (h.signed_fixed ⟨_,ha⟩) (h.signed_fixed ⟨_,hb⟩)
    ib sum aa bb tot
  obtain ⟨_,cx,nx⟩ := n
  exact real_draw h (den_pos C) num div (p.norm_scale r pr h.no_box h.drawing_comm
    (h.mark_conj ⟨_,hd⟩) cx cs prod dd (h.drawing_comm nx) (h.drawing_comm ns))

theorem step_draw (enc : PointEncoded Q e f i C x) (n : NormGraph Q e f x a)
    (s : Plus Q e f e a b) : PointEncoded Q e f i (stepCode C) b := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,hd⟩ := CodeDraw.number h (den C)
  obtain ⟨_,_,num,da⟩ := Root.fraction h (den_pos C) hd (norm_draw h enc n)
  obtain ⟨_,tot,add⟩ := PairReading.numeral_add h hd num
  have rd := numeral_radial hd
  obtain ⟨_,db⟩ := p.product_exists r pr rd s.1
  have g := p.left_dist r pr h.no_box s (p.times_one r rd) da db
  exact real_draw h (den_pos C) tot hd (p.single ho g add ▸ db)

#print axioms den_pos
#print axioms star_draw
#print axioms norm_draw
#print axioms step_draw
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
