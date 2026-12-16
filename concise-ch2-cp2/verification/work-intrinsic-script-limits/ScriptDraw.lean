import ModReturnPair

/-! Finite code calculations used to recover the modulus of a script.
    Only the finite basis is needed to draw the samples. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
open Concise.NativeIncidenceDiagram (GaussianCode PointEncoded IntegerReading NormGraph)
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Flow Seed
open NativeIncidencePlane (Radial Origin Numeral Plus Times Opposite Conjugate)
open PencilMoves (zero_axis product_axis cancel_factor)

variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z a b d : X} {C : GaussianCode}
variable (h : Basis.Basic Q e f i)
include h

theorem encode (C : GaussianCode) : ∃ x, PointEncoded Q e f i C x := by
  obtain ⟨x,v⟩ := Basis.draw h C
  exact ⟨x,Basis.complete h v⟩

theorem code_axis (enc : PointEncoded Q e f i C x) : Radial Q e x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,g,_⟩ := Basis.sound h enc
  exact g.2.1

theorem norm_of_axis (hx : Radial Q e x) : ∃ a, NormGraph Q e f x a := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,cx⟩ := p.conjugate_exists r hx
  obtain ⟨_,mx⟩ := p.product_exists r s cx.2.1 hx
  exact ⟨_,_,cx,mx⟩

theorem draw_neg_literal {j : Int} (g : IntegerReading Q e f j x) :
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
  obtain ⟨a,b,d,m,s,ha,hb,hd,ib,sum,prod⟩ := Basis.sound h enc
  obtain ⟨u,hu,o,ho,neg⟩ := draw_neg_literal h hb
  have cb := h.signed_fixed ⟨_,hb⟩
  obtain ⟨_,bb⟩ := p.product_exists r pr cb.1 cb.1
  obtain ⟨v,cv,⟨_,hz,op⟩,_⟩ := h.turning.imag_term cb ib bb
  obtain ⟨_,ci,_⟩ := h.imag_unit
  have ri := ci.1
  obtain ⟨_,iu⟩ := p.product_exists r pr ri (h.signed_axis ⟨_,hu⟩)
  have add := p.left_dist r pr h.no_box neg ib iu (h.times_zero ri ho)
  have iv : Times Q e f i u v := p.cancel ho add (p.zero_unique hz ho ▸ op) ▸ iu
  obtain ⟨_,cs⟩ := p.conjugate_exists r sum.1
  exact Basis.complete h ⟨a,u,d,v,_,ha,hu,hd,iv,
    ((p.conj_plus r (h.signed_fixed ⟨_,ha⟩) cv cs).mp sum),
    ((p.conj_times r (h.mark_conj ⟨_,hd⟩) cx cs).mp prod)⟩

theorem draw_square_literal {j : Int} (g : IntegerReading Q e f j x) :
    ∃ y, Numeral Q e f (mag j * mag j) y ∧ Times Q e f x x y := by
  cases j with
  | ofNat n => exact h.numeral_mul (n:=n) (m:=n) g g
  | negSucc n =>
    obtain ⟨_,p,r,pr,_⟩ := h.ground
    have rx := h.signed_axis ⟨_,g⟩
    obtain ⟨u,num,_,ho,op⟩ := g
    obtain ⟨y,hy,uu⟩ := h.numeral_mul num num
    obtain ⟨_,ux⟩ := p.product_exists r pr (numeral_radial num) rx
    obtain ⟨_,xx⟩ := p.product_exists r pr rx rx
    have l := p.left_dist r pr h.no_box op uu ux (h.times_zero (numeral_radial num) ho)
    have k := p.left_dist r pr h.no_box op (h.drawing_comm ux) xx (h.times_zero rx ho)
    exact ⟨y,hy,p.cancel ho k (p.commute ho l) ▸ xx⟩

theorem real_draw {u v : Nat} (pos : 0 < v)
    (num : Numeral Q e f u a) (div : Numeral Q e f v d) (prod : Times Q e f d x a) :
    PointEncoded Q e f i (Root.realCode u v) x := by
  cases v with
  | zero => exact False.elim (Nat.lt_irrefl _ pos)
  | succ k =>
    obtain ⟨_,p,r,_,_⟩ := h.ground
    obtain ⟨o,ho⟩ := r.origin
    obtain ⟨_,ci,_⟩ := h.imag_unit
    exact Basis.complete h ⟨a,o,d,o,a,num,ho,div,h.times_zero ci.1 ho,
      p.plus_zero (numeral_radial num) ho,prod⟩

/-- A positive real denominator clears once. Its conjugate is itself,
    hence cancellation also fixes the quotient. -/
theorem real_fraction {u v : Nat} (pos : 0 < v) (div : Numeral Q e f v d)
    (enc : PointEncoded Q e f i (Root.realCode u v) x) :
    Conjugate Q e f x x ∧ ∃ a, Numeral Q e f u a ∧ Times Q e f d x a := by
  cases v with
  | zero => exact False.elim (Nat.lt_irrefl _ pos)
  | succ k =>
    obtain ⟨_,p,r,pr,_⟩ := h.ground
    obtain ⟨a,num⟩ := h.number u
    have nz := h.mark_nonzero ⟨k,div⟩
    obtain ⟨y,_,prod,_⟩ := p.divide pr (numeral_radial div) nz (numeral_radial num)
    have ey := real_draw h pos num div prod
    obtain rfl := Basis.view_single h (Basis.sound h ey) (Basis.sound h enc)
    obtain ⟨_,cx⟩ := p.conjugate_exists r (code_axis h ey)
    have ca := h.signed_fixed ⟨.ofNat u,num⟩
    have ds := (p.conj_times r (h.mark_conj ⟨k,div⟩) cx ca).mp prod
    exact ⟨cancel_factor (p.full_rays r pr) nz ds prod ▸ cx,a,num,prod⟩

theorem norm_draw (enc : PointEncoded Q e f i C x) (n : NormGraph Q e f x a) :
    PointEncoded Q e f i (normCode C) a := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,_,_,_,_,ha,hb,hd,ib,sum,prod⟩ := Basis.sound h enc
  obtain ⟨_,na,aa⟩ := draw_square_literal h ha
  obtain ⟨_,nb,bb⟩ := draw_square_literal h hb
  obtain ⟨_,num,tot⟩ := h.numeral_add na nb
  obtain ⟨_,div,dd⟩ := h.numeral_mul hd hd
  obtain ⟨_,cs,ns⟩ := h.imag_norm (h.signed_fixed ⟨_,ha⟩) (h.signed_fixed ⟨_,hb⟩)
    ib sum aa bb tot
  obtain ⟨_,cx,nx⟩ := n
  exact real_draw h (den_pos C) num div (p.norm_scale r pr h.no_box h.drawing_comm
    (h.mark_conj ⟨_,hd⟩) cx cs prod dd (h.drawing_comm nx) (h.drawing_comm ns))

theorem step_draw (enc : PointEncoded Q e f i C x) (n : NormGraph Q e f x a)
    (s : Plus Q e f e a b) : PointEncoded Q e f i (stepCode C) b := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,hd⟩ := h.number (den C)
  obtain ⟨_,_,num,da⟩ := real_fraction h (den_pos C) hd (norm_draw h enc n)
  obtain ⟨_,tot,add⟩ := h.numeral_add hd num
  have rd := numeral_radial hd
  obtain ⟨_,db⟩ := p.product_exists r pr rd s.1
  have g := p.left_dist r pr h.no_box s (p.times_one r rd) da db
  exact real_draw h (den_pos C) tot hd (p.single ho g add ▸ db)

theorem draw_numeral_pos {n : Nat} (pos : 0 < n) (num : Numeral Q e f n x) : ¬ Origin Q x := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl _ pos)
  | succ k => exact h.mark_nonzero ⟨k,num⟩

theorem exact_product {a d k : Nat} (g : Flow.Moving.Interval a d k) (pd : 0 < d)
    (lo : PointEncoded Q e f i (Root.realCode g.lo g.den) x)
    (hi : PointEncoded Q e f i (Root.realCode g.hi g.den) y)
    (target : PointEncoded Q e f i (Root.realCode a d) z) :
    Conjugate Q e f x x ∧ Times Q e f x y z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨s,hs⟩ := h.number g.den
  obtain ⟨rx,l,hl,sx⟩ := real_fraction h g.positive hs lo
  obtain ⟨ry,u,hu,sy⟩ := real_fraction h g.positive hs hi
  obtain ⟨b,hb⟩ := h.number d
  obtain ⟨_,c,hc,bz⟩ := real_fraction h pd hb target
  obtain ⟨t,ht,ss⟩ := h.numeral_mul hs hs
  obtain ⟨q,hq,lu⟩ := h.numeral_mul hl hu
  obtain ⟨m,hm,qb⟩ := h.numeral_mul hq hb
  obtain ⟨n,hn,ct⟩ := h.numeral_mul hc ht
  have mn := (Axis.numeral_iff h.frame hm hn).mpr g.product
  obtain ⟨w,xy⟩ := p.product_exists r pr rx.1 ry.1
  have tw := h.clear_product sx sy xy ss lu
  obtain ⟨_,bw⟩ := p.product_exists r pr (numeral_radial hb) (product_axis xy)
  obtain ⟨_,tb⟩ := p.product_exists r pr (numeral_radial ht) (numeral_radial hb)
  obtain ⟨_,vw⟩ := p.product_exists r pr (product_axis tb) (product_axis xy)
  obtain ⟨_,tr⟩ := p.product_exists r pr (numeral_radial ht) (product_axis bw)
  have em := p.mul_assoc r pr h.no_box (h.drawing_comm tb) tw vw (h.drawing_comm qb)
  have et := p.mul_assoc r pr h.no_box tb bw vw tr
  have same := (et.symm.trans em).trans mn
  have rays := p.full_rays r pr
  have nt := draw_numeral_pos h (Nat.mul_pos g.positive g.positive) ht
  have eq := cancel_factor rays nt (same ▸ tr) (h.drawing_comm ct)
  have wz := cancel_factor rays (draw_numeral_pos h pd hb) (eq ▸ bw) bz
  exact ⟨rx,wz ▸ xy⟩

#print axioms encode
#print axioms code_axis
#print axioms norm_of_axis
#print axioms draw_neg_literal
#print axioms star_draw
#print axioms draw_square_literal
#print axioms real_draw
#print axioms real_fraction
#print axioms norm_draw
#print axioms step_draw
#print axioms draw_numeral_pos
#print axioms exact_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ScriptLimit
