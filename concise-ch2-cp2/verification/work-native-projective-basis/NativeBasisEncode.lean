import NativeBasisBase

/-! A drawing of a Gaussian code in a fresh radial geometry.
For the reciprocal, the zero test would identify the two cross
products d·1 and 0·1. Uniqueness of integer readings suffices to
exclude it. Neither code uniqueness nor a limit test is used. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open NativeIncidencePlane (Origin Radial Numeral Plus Times Inverse)
open PencilMoves (zero_axis product_axis cancel_factor)
open CodeDraw (denominator)
variable {X : Type} {Q : X → X → Prop} {e f i x y z u v w a b d o : X}
variable {j k l m r s : Int} {n : Nat} {C : GaussianCode}
variable (h : Basic Q e f i)
include h

namespace Encoding
theorem unit_den (j k : Int) : IntegerTerm.Draw Q e f (PointCode.den ⟨j,k,0⟩) e :=
  denominator h.unit_number

/-- The computed numerators and denominator have the same three
drawings as the prescribed code. Reuse each cross product twice. -/
theorem test {c : GaussianCode} {A B D : IntegerTerm}
    (hx : IntegerReading Q e f c.re x) (hy : IntegerReading Q e f c.im y)
    (hd : Numeral Q e f c.den.succ d)
    (ha : IntegerTerm.Draw Q e f A x) (hb : IntegerTerm.Draw Q e f B y)
    (hn : IntegerTerm.Draw Q e f D d) : PointCode.Test Q e f c A B D := by
  obtain ⟨_,p,t,s,_⟩ := h.ground
  obtain ⟨_,xd⟩ := p.product_exists t s (h.signed_axis ⟨_,hx⟩) (numeral_radial hd)
  obtain ⟨_,yd⟩ := p.product_exists t s (h.signed_axis ⟨_,hy⟩) (numeral_radial hd)
  have den := denominator (c:=c) hd
  exact ⟨⟨_,⟨x,hx,d,hn,xd⟩,x,ha,d,den,xd⟩,⟨_,⟨y,hy,d,hn,yd⟩,y,hb,d,den,yd⟩⟩

theorem zero (ho : Origin Q o) : PointEncoded Q e f i ⟨0,0,0⟩ o :=
  ⟨.zero,test h ho ho h.unit_number ho ho rfl,ho⟩

theorem one : PointEncoded Q e f i ⟨1,0,0⟩ e := by
  obtain ⟨_,ho⟩ := h.panel.reflection.origin
  exact ⟨.one,test h h.unit_number ho h.unit_number rfl ho rfl,rfl⟩

theorem imag : PointEncoded Q e f i ⟨0,1,0⟩ i := by
  obtain ⟨_,ho⟩ := h.panel.reflection.origin
  exact ⟨.imag,test h ho h.unit_number h.unit_number ho rfl rfl,rfl⟩

theorem add (hx : IntegerReading Q e f j x) (hy : IntegerReading Q e f k y)
    (hu : IntegerReading Q e f l u) (hv : IntegerReading Q e f m v)
    (ha : IntegerReading Q e f r a) (hb : IntegerReading Q e f s b)
    (sum : Plus Q e f x u a) (sum' : Plus Q e f y v b) :
    PointCode.Add Q e f ⟨j,k,0⟩ ⟨l,m,0⟩ ⟨r,s,0⟩ := by
  obtain ⟨_,p,t,_,_⟩ := h.ground
  have left := unit_den h j k
  have right := unit_den h l m
  have mul {j : Int} {x : X} (g : IntegerReading Q e f j x) :=
    p.times_one t (h.signed_axis ⟨j,g⟩)
  exact test h ha hb h.unit_number
    ⟨x,⟨x,hx,e,right,mul hx⟩,u,⟨u,hu,e,left,mul hu⟩,sum⟩
    ⟨y,⟨y,hy,e,right,mul hy⟩,v,⟨v,hv,e,left,mul hv⟩,sum'⟩
    ⟨e,left,e,right,p.one_times (.inl rfl)⟩

theorem numeral (hx : Numeral Q e f n x) : PointEncoded Q e f i ⟨.ofNat n,0,0⟩ x := by
  refine Nat.rec (motive := fun m => ∀ {y}, Numeral Q e f m y →
    PointEncoded Q e f i ⟨.ofNat m,0,0⟩ y) (fun ho => zero h ho) ?_ n hx
  intro m ih y hy
  obtain ⟨_,p,t,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := t.origin
  obtain ⟨u,prev,step⟩ := id hy
  obtain ⟨A,code,draw⟩ := ih prev
  obtain ⟨B,unit,oneDraw⟩ := one h
  have testAdd : PointCode.Add Q e f ⟨.ofNat m,0,0⟩ ⟨1,0,0⟩ ⟨.ofNat m.succ,0,0⟩ :=
    add h prev ho h.unit_number ho hy ho step (p.plus_zero (zero_axis ho) ho)
  exact ⟨.add A B,⟨_,_,code,unit,testAdd⟩,u,draw,e,oneDraw,step⟩

theorem signed (hx : IntegerReading Q e f j x) : PointEncoded Q e f i ⟨j,0,0⟩ x := by
  cases j with
  | ofNat n => exact numeral h hx
  | negSucc n =>
    obtain ⟨_,p,t,_,_⟩ := h.ground
    obtain ⟨o,ho⟩ := t.origin
    obtain ⟨u,hu,neg⟩ := id hx
    obtain ⟨A,code,draw⟩ := numeral h (n:=n.succ) hu
    have testNeg : PointCode.Neg Q e f ⟨.ofNat n.succ,0,0⟩ ⟨.negSucc n,0,0⟩ :=
      test h hx ho h.unit_number ⟨u,hu,neg⟩
        ⟨o,ho,o,ho,p.plus_zero (zero_axis ho) ho⟩ (unit_den h _ _)
    exact ⟨.neg A,⟨_,code,testNeg⟩,u,draw,neg⟩

theorem imaginary (hy : IntegerReading Q e f k y) (mul : Times Q e f i y u) :
    PointEncoded Q e f i ⟨0,k,0⟩ u := by
  obtain ⟨_,p,t,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := t.origin
  obtain ⟨A,imagCode,imagDraw⟩ := imag h
  obtain ⟨B,signedCode,signedDraw⟩ := signed h hy
  have yr := h.signed_axis ⟨_,hy⟩
  have one := h.unit_number
  have mulCode : PointCode.Mul Q e f ⟨0,1,0⟩ ⟨k,0,0⟩ ⟨0,k,0⟩ :=
    test h ho hy one
      ⟨o,⟨o,ho,y,hy,h.drawing_comm (h.times_zero yr ho)⟩,
        o,⟨e,one,o,ho,p.one_times (zero_axis ho)⟩,p.plus_zero (zero_axis ho) ho⟩
      ⟨o,⟨o,ho,o,ho,h.times_zero (zero_axis ho) ho⟩,
        y,⟨e,one,y,hy,p.one_times yr⟩,p.commute ho (p.plus_zero yr ho)⟩
      ⟨e,unit_den h _ _,e,unit_den h _ _,p.one_times (.inl rfl)⟩
  exact ⟨.mul A B,⟨_,_,imagCode,signedCode,mulCode⟩,i,imagDraw,y,signedDraw,mul⟩

theorem numerator (hx : IntegerReading Q e f j x) (hy : IntegerReading Q e f k y)
    (mul : Times Q e f i y u) (sum : Plus Q e f x u v) :
    PointEncoded Q e f i ⟨j,k,0⟩ v := by
  obtain ⟨_,p,t,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := t.origin
  obtain ⟨A,realCode,realDraw⟩ := signed h hx
  obtain ⟨B,imagCode,imagDraw⟩ := imaginary h hy mul
  have sumCode : PointCode.Add Q e f ⟨j,0,0⟩ ⟨0,k,0⟩ ⟨j,k,0⟩ :=
    add h hx ho ho hy hx hy (p.plus_zero (h.signed_axis ⟨_,hx⟩) ho)
      (p.commute ho (p.plus_zero (h.signed_axis ⟨_,hy⟩) ho))
  exact ⟨.add A B,⟨_,_,realCode,imagCode,sumCode⟩,x,realDraw,u,imagDraw,sum⟩

/-- In the point test for multiplication by 1/(n+1), the computed
integer expressions draw exactly x, y and the given successor d. -/
theorem scale {c : GaussianCode} (hx : IntegerReading Q e f j x) (hy : IntegerReading Q e f k y)
    (hd : Numeral Q e f n.succ d)
    (accept : ∀ A B D, IntegerTerm.Draw Q e f A x → IntegerTerm.Draw Q e f B y →
      IntegerTerm.Draw Q e f D d → PointCode.Test Q e f c A B D) :
    PointCode.Mul Q e f ⟨j,k,0⟩ ⟨1,0,n⟩ c := by
  obtain ⟨_,p,t,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := t.origin
  have xr := h.signed_axis ⟨_,hx⟩
  have yr := h.signed_axis ⟨_,hy⟩
  have one := h.unit_number
  exact accept _ _ _
    ⟨x,⟨x,hx,e,one,p.times_one t xr⟩,
      o,⟨y,hy,o,ho,h.times_zero yr ho⟩,p.commute ho (p.plus_zero xr ho)⟩
    ⟨o,⟨x,hx,o,ho,h.times_zero xr ho⟩,
      y,⟨y,hy,e,one,p.times_one t yr⟩,p.commute ho (p.plus_zero yr ho)⟩
    ⟨e,unit_den h _ _,d,denominator hd,p.one_times (numeral_radial hd)⟩

theorem reciprocal (hd : Numeral Q e f n.succ d) (inv : Inverse Q e f d w) :
    PointEncoded Q e f i ⟨1,0,n⟩ w := by
  obtain ⟨_,p,t,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := t.origin
  have dn := h.mark_nonzero ⟨n,hd⟩
  have dr := numeral_radial hd
  have natural := numeral h hd
  have nz : ¬ PointCode.Zero Q e f ⟨.ofNat n.succ,0,0⟩ := by
    intro bad
    obtain ⟨a,left,right⟩ := bad.1
    have l : a=d := h.int_single left ⟨d,hd,e,rfl,p.times_one t dr⟩
    have r : a=o := h.int_single right ⟨o,ho,e,unit_den h _ _,p.times_one t (zero_axis ho)⟩
    exact dn ((r.symm.trans l) ▸ ho)
  have product : PointCode.Mul Q e f ⟨.ofNat n.succ,0,0⟩ ⟨1,0,n⟩ ⟨1,0,0⟩ := by
    refine scale h (j:=.ofNat n.succ) (k:=0) hd ho hd ?_
    intro A B D ha hb hn
    have den := unit_den h 1 0
    exact ⟨⟨d,⟨e,h.unit_number,d,hn,p.one_times dr⟩,d,ha,e,den,p.times_one t dr⟩,
      ⟨o,⟨o,ho,d,hn,h.drawing_comm (h.times_zero dr ho)⟩,
        o,hb,e,den,p.times_one t (zero_axis ho)⟩⟩
  obtain ⟨T,code,draw⟩ := natural
  exact ⟨.inv T,⟨_,code,nz,product⟩,d,draw,inv⟩

theorem fraction (hx : IntegerReading Q e f j x) (hy : IntegerReading Q e f k y)
    (hd : Numeral Q e f n.succ d) (mul : Times Q e f i y u)
    (sum : Plus Q e f x u v) (inv : Inverse Q e f d w) (out : Times Q e f v w z) :
    PointEncoded Q e f i ⟨j,k,n⟩ z := by
  obtain ⟨A,ac,ad⟩ := numerator h hx hy mul sum
  obtain ⟨B,bc,bd⟩ := reciprocal h hd inv
  have product : PointCode.Mul Q e f ⟨j,k,0⟩ ⟨1,0,n⟩ ⟨j,k,n⟩ :=
    scale h hx hy hd (fun _ _ _ => test h hx hy hd)
  exact ⟨.mul A B,⟨_,_,ac,bc,product⟩,v,ad,w,bd,out⟩

#print axioms signed
#print axioms reciprocal
#print axioms fraction
end Encoding

theorem complete (g : CodeView Q e f i C x) : PointEncoded Q e f i C x := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,_,_,_,_,ha,hb,hd,imag,sum,prod⟩ := g
  obtain ⟨_,wr,_,inv,_⟩ :=
    p.right_inverse r t (numeral_radial hd) (h.mark_nonzero ⟨_,hd⟩)
  obtain ⟨_,out⟩ := p.product_exists r t wr sum.1
  have eq := p.undo r t h.no_box (h.drawing_comm inv) prod out
  exact Encoding.fraction h ha hb hd imag sum inv (eq.symm ▸ h.drawing_comm out)

theorem draw (C : GaussianCode) : ∃ x, CodeView Q e f i C x := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨a,ha⟩ := h.literal C.re
  obtain ⟨b,hb⟩ := h.literal C.im
  obtain ⟨d,hd⟩ := h.number C.den.succ
  obtain ⟨_,ci,_⟩ := h.imag_unit
  obtain ⟨_,imag⟩ := p.product_exists r t ci.1 (h.signed_axis ⟨_,hb⟩)
  obtain ⟨_,sum⟩ := p.sum_exists ho (h.signed_axis ⟨_,ha⟩) (product_axis imag)
  obtain ⟨x,_,prod,_⟩ := p.divide t (numeral_radial hd) (h.mark_nonzero ⟨_,hd⟩) sum.1
  exact ⟨x,a,b,d,_,_,ha,hb,hd,imag,sum,prod⟩

theorem view_single (u : CodeView Q e f i C x) (v : CodeView Q e f i C y) : x=y := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,_,_,ha,hb,hd,imag,sum,prod⟩ := u
  obtain ⟨_,_,_,_,_,ha',hb',hd',imag',sum',prod'⟩ := v
  obtain rfl := h.int_single (A:=.lit C.re) ha ha'
  obtain rfl := h.int_single (A:=.lit C.im) hb hb'
  obtain rfl := h.int_single (A:=.nat C.den.succ) hd hd'
  obtain rfl := (p.full_rays r t).single imag imag'
  obtain rfl := p.single ho sum sum'
  exact cancel_factor (p.full_rays r t) (h.mark_nonzero ⟨_,hd⟩) prod prod'

#print axioms complete
#print axioms draw
#print axioms view_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
