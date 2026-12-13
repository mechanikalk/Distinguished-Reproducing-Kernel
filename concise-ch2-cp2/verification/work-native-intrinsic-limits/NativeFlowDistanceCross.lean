import NativeFlowDraw

/-! The cross products in PointNear draw the real and imaginary parts
of the actual difference after scaling by the common denominator. -/
set_option genInjectivity false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open NativeIncidencePlane (Origin Radial Numeral Plus Times Difference Conjugate)
open PencilMoves (zero_axis product_axis)
open IntegerTerm (denominator)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z a b c d j k u v w m t l r : X}
variable {C D : GaussianCode} {n : Nat} {A B : IntegerTerm}
variable (h : Three Q e f i)

namespace Cross
def part (u : Int) (D : GaussianCode) : IntegerTerm := .mul (.lit u) (denominator D)
def delta (C D : GaussianCode) (field : GaussianCode → Int) : IntegerTerm :=
  .sub (part (field C) D) (part (field D) C)
def squared (C D : GaussianCode) : IntegerTerm :=
  let a := delta C D GaussianCode.re
  let b := delta C D GaussianCode.im
  .add (.mul a a) (.mul b b)

include h

theorem literal (g : IntegerTerm.Draw Q e f A x) : LiteralPoint Q e f x := by
  obtain ⟨v,dv,_⟩ := int_match h h g g
  exact ⟨v,dv⟩

private theorem expand (enc : PointEncoded Q e f i C x)
    (hk : Numeral Q e f C.den.succ k) (hl : Numeral Q e f D.den.succ l)
    (kl : Times Q e f k l t) :
    ∃ a b m s, IntegerTerm.Draw Q e f (part C.re D) a ∧
      IntegerTerm.Draw Q e f (part C.im D) b ∧ Times Q e f i b m ∧
      Plus Q e f a m s ∧ Times Q e f t x s := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨a,b,_,m,s,ha,hb,hd,ib,sum,prod⟩ := (encoded_iff_multiplied h).mp enc
  obtain rfl := (Axis.numeral_iff (Axis.from_pressure (pressure_iff.mpr h)) hd hk).mpr rfl
  have rl := numeral_radial hl
  obtain ⟨_,al⟩ := p.product_exists r pr (h.signed_axis ⟨_,ha⟩) rl
  obtain ⟨_,bl⟩ := p.product_exists r pr (h.signed_axis ⟨_,hb⟩) rl
  obtain ⟨_,ml⟩ := p.product_exists r pr (product_axis ib) rl
  obtain ⟨_,sl⟩ := p.product_exists r pr sum.1 rl
  obtain ⟨_,ibl⟩ := p.product_exists r pr (term_axis h (t:=.imag) rfl) (product_axis bl)
  have eq := p.mul_assoc r pr h.no_box ib bl ml ibl
  obtain ⟨_,_,dx⟩ := enc
  have rx := term_axis h dx
  obtain ⟨_,tx⟩ := p.product_exists r pr (product_axis kl) rx
  have out := p.mul_assoc r pr h.no_box (h.drawing_comm kl) prod tx (h.drawing_comm sl)
  have dl := CodeDraw.denominator (c:=D) hl
  exact ⟨_,_,_,_,⟨_,ha,_,dl,al⟩,⟨_,hb,_,dl,bl⟩,eq.symm ▸ ibl,
    p.right_dist r pr h.no_box sum al ml sl,out ▸ tx⟩

private theorem subtract (u : IntegerTerm.Draw Q e f A x) (v : IntegerTerm.Draw Q e f B y) :
    ∃ z, IntegerTerm.Draw Q e f (.sub A B) z ∧ Plus Q e f y z x ∧
      Conjugate Q e f z z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨z,sub⟩ := p.solve ho (h.signed_axis (literal h v)) (h.signed_axis (literal h u))
  have dz : IntegerTerm.Draw Q e f (.sub A B) z := ⟨_,u,_,v,sub⟩
  exact ⟨z,dz,sub,h.signed_fixed (literal h dz)⟩

private theorem interchange (ab : Plus Q e f a b u) (cd : Plus Q e f c d v)
    (ac : Plus Q e f a c x) (bd : Plus Q e f b d y) (total : Plus Q e f x y t) :
    Plus Q e f u v t := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,cy⟩ := p.sum_exists ho ((p.vertical ho).mpr ac).axes.2.1 bd.1
  have first := p.regroup r pr h.no_box ac cy total
  have mid := p.regroup r pr h.no_box bd (p.commute ho cd) (p.commute ho cy)
  obtain ⟨_,uv⟩ := p.sum_exists ho ab.1 cd.1
  exact p.add_assoc r pr h.no_box ab mid uv first ▸ uv

private theorem components (ex : PointEncoded Q e f i C x) (ey : PointEncoded Q e f i D y)
    (hk : Numeral Q e f C.den.succ k) (hl : Numeral Q e f D.den.succ l)
    (kl : Times Q e f k l t) (diff : Difference Q e f x y d) :
    ∃ a b m s, IntegerTerm.Draw Q e f (delta C D GaussianCode.re) a ∧
      IntegerTerm.Draw Q e f (delta C D GaussianCode.im) b ∧
      Conjugate Q e f a a ∧ Conjugate Q e f b b ∧ Times Q e f i b m ∧
      Plus Q e f a m s ∧ Times Q e f t d s := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,_,ax,bx,ix,sx,tx⟩ := expand h ex hk hl kl
  obtain ⟨_,_,_,_,ay,by',iy,sy,ty⟩ := expand h ey hl hk (h.drawing_comm kl)
  obtain ⟨_,a,real,ca⟩ := subtract h ax ay
  obtain ⟨_,b,imag,cb⟩ := subtract h bx by'
  obtain ⟨_,ib⟩ := p.product_exists r pr (term_axis h (t:=.imag) rfl) cb.1
  obtain ⟨_,sum⟩ := p.sum_exists ho ca.1 (product_axis ib)
  obtain ⟨_,td⟩ := p.product_exists r pr (product_axis kl) ((p.vertical ho).mpr diff).axes.2.1
  have j := p.left_dist r pr h.no_box imag iy ib ix
  have eq := p.cancel ho (p.left_dist r pr h.no_box diff ty td tx)
    (interchange h sy sum real j sx)
  exact ⟨_,_,_,_,a,b,ca,cb,ib,sum,eq ▸ td⟩

theorem scaled (ex : PointEncoded Q e f i C x) (ey : PointEncoded Q e f i D y)
    (diff : Difference Q e f x y d) (norm : NormGraph Q e f d a) :
    ∃ u v, IntegerTerm.Draw Q e f (squared C D) u ∧
      IntegerTerm.Draw Q e f (.mul (.mul (denominator C) (denominator D))
        (.mul (denominator C) (denominator D))) v ∧
      PositiveMark Q e f v ∧ Times Q e f v a u := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,hk⟩ := CodeDraw.number h C.den.succ
  obtain ⟨_,hl⟩ := CodeDraw.number h D.den.succ
  obtain ⟨t,kl⟩ := p.product_exists r pr (numeral_radial hk) (numeral_radial hl)
  have mt := h.mark_product ⟨_,hk⟩ ⟨_,hl⟩ kl
  have dt : IntegerTerm.Draw Q e f (.mul (denominator C) (denominator D)) t :=
    ⟨_,CodeDraw.denominator (c:=C) hk,_,CodeDraw.denominator (c:=D) hl,kl⟩
  obtain ⟨_,_,_,_,da,db,ca,cb,ib,sum,td⟩ := components h ex ey hk hl kl diff
  obtain ⟨_,aa⟩ := p.product_exists r pr ca.1 ca.1
  obtain ⟨_,bb⟩ := p.product_exists r pr cb.1 cb.1
  obtain ⟨_,tt⟩ := p.product_exists r pr mt.axis mt.axis
  obtain ⟨_,s⟩ := p.sum_exists ho (product_axis aa) (product_axis bb)
  have ns := h.imag_norm ca cb ib sum aa bb s
  exact ⟨_,_,⟨_,⟨_,da,_,da,aa⟩,_,⟨_,db,_,db,bb⟩,s⟩,⟨_,dt,_,dt,tt⟩,
    h.mark_product mt mt tt,norm_times h ⟨_,h.mark_conj mt,tt⟩ norm ns td⟩

#print axioms literal
#print axioms scaled
end Cross
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
