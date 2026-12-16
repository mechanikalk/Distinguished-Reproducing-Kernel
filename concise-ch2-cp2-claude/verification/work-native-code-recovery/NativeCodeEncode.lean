import NativeCodeEncodeLiterals

/-! Construct a drawing of (j + i·k)/(n+1). The two tokens j,k
are read on the radial. The successor mark is nonzero and has a
geometric inverse. Its inverse test is checked directly by the
two cross products with the unit code. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Numeral Plus Times Opposite Inverse)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z u v w a b d o : X}
variable {j k l m r s : Int} {n : Nat}

namespace CodeDraw
variable (h : Three Q e f i)
include h

theorem zero_times (ho : Origin Q o) (hx : Radial Q e x) : Times Q e f o x o := by
  have p := h.ground.2.moves
  obtain ⟨_,g⟩ := p.make e x (.inl rfl) hx
  exact ⟨o,_,p.on_axis (zero_axis ho) ho,g,zero_axis ho⟩

theorem imaginary (hy : IntegerReading Q e f k y) (mul : Times Q e f i y u) :
    PointEncoded Q e f i ⟨0,k,0⟩ u := by
  obtain ⟨_,p,t,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := t.origin
  obtain ⟨A,imagCode,imagDraw⟩ := imag h
  obtain ⟨B,signedCode,signedDraw⟩ := signed h hy
  have yr := h.signed_axis ⟨_,hy⟩
  have one := unit_number h
  have mulCode : PointCode.Mul Q e f ⟨0,1,0⟩ ⟨k,0,0⟩ ⟨0,k,0⟩ :=
    test h ho hy one
      ⟨o,⟨o,ho,y,hy,zero_times h ho yr⟩,
        o,⟨e,one,o,ho,p.one_times (zero_axis ho)⟩,p.plus_zero (zero_axis ho) ho⟩
      ⟨o,⟨o,ho,o,ho,times_zero h (zero_axis ho) ho⟩,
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
  have one := unit_number h
  exact accept _ _ _
    ⟨x,⟨x,hx,e,one,p.times_one t xr⟩,
      o,⟨y,hy,o,ho,times_zero h yr ho⟩,p.commute ho (p.plus_zero xr ho)⟩
    ⟨o,⟨x,hx,o,ho,times_zero h xr ho⟩,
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
    have eq := h.code_unique natural (y:=o) ⟨.zero,bad,ho⟩
    exact dn (eq.symm ▸ ho)
  have product : PointCode.Mul Q e f ⟨.ofNat n.succ,0,0⟩ ⟨1,0,n⟩ ⟨1,0,0⟩ := by
    refine scale h (j:=.ofNat n.succ) (k:=0) hd ho hd ?_
    intro A B D ha hb hn
    have den := unit_den h 1 0
    exact ⟨⟨d,⟨e,unit_number h,d,hn,p.one_times dr⟩,d,ha,e,den,p.times_one t dr⟩,
      ⟨o,⟨o,ho,d,hn,zero_times h ho dr⟩,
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

theorem number (n : Nat) : ∃ d, Numeral Q e f n d := by
  obtain ⟨_,p,t,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := t.origin
  refine Nat.rec (motive := fun k => ∃ x, Numeral Q e f k x) ⟨o,ho⟩ ?_ n
  intro k prev
  obtain ⟨_,num⟩ := prev
  obtain ⟨_,add⟩ := p.sum_exists ho (numeral_radial num) (.inl rfl)
  exact ⟨_,_,num,add⟩

theorem literal (j : Int) : ∃ x, IntegerReading Q e f j x := by
  cases j with
  | ofNat n => exact number h n
  | negSucc n =>
    obtain ⟨_,p,t,_,_⟩ := h.ground
    obtain ⟨o,ho⟩ := t.origin
    obtain ⟨_,num⟩ := number h n.succ
    obtain ⟨_,add⟩ := p.solve ho (numeral_radial num) (zero_axis ho)
    exact ⟨_,_,num,o,ho,add⟩

#print axioms zero_times
#print axioms number
#print axioms literal
#print axioms imaginary
#print axioms numerator
#print axioms scale
#print axioms reciprocal
#print axioms fraction
end CodeDraw

theorem encode (h : Three Q e f i) (z : GaussianCode) :
    ∃ x, PointEncoded Q e f i z x := by
  obtain ⟨j,k,n⟩ := z
  obtain ⟨_,p,t,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := t.origin
  obtain ⟨x,hx⟩ := CodeDraw.literal h j
  obtain ⟨y,hy⟩ := CodeDraw.literal h k
  have xr := h.signed_axis ⟨_,hx⟩
  have yr := h.signed_axis ⟨_,hy⟩
  obtain ⟨d,hd⟩ := CodeDraw.number h n.succ
  obtain ⟨_,wr,_,inv,_⟩ := p.right_inverse t s (numeral_radial hd) (h.mark_nonzero ⟨n,hd⟩)
  obtain ⟨_,mul⟩ := p.product_exists t s (term_axis h (t:=.imag) rfl) yr
  obtain ⟨_,sum⟩ := p.sum_exists ho xr (PencilMoves.product_axis mul)
  obtain ⟨_,out⟩ := p.product_exists t s sum.1 wr
  exact ⟨_,CodeDraw.fraction h hx hy hd mul sum inv out⟩

#print axioms encode
end Concise.NativeIncidenceDiagram.LocalBook.Profile
