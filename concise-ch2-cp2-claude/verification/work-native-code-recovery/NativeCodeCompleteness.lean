import NativeCodeEncode

/-! The geometric cross-product equation characterizes every code.
A common positive denominator for the two coordinates of a finite
drawing then supplies a code in the converse direction. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Numeral Plus Times Inverse)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y a b d m s : X}
variable (h : Three Q e f i)
include h

theorem encode_multiplied {z : GaussianCode}
    (ha : IntegerReading Q e f z.re a) (hb : IntegerReading Q e f z.im b)
    (hd : Numeral Q e f z.den.succ d) (imag : Times Q e f i b m)
    (sum : Plus Q e f a m s) (prod : Times Q e f d x s) :
    PointEncoded Q e f i z x := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,wr,_,inv,_⟩ :=
    p.right_inverse r t (numeral_radial hd) (h.mark_nonzero ⟨_,hd⟩)
  obtain ⟨_,out⟩ := p.product_exists r t wr sum.1
  have eq := p.undo r t h.no_box (h.drawing_comm inv) prod out
  exact CodeDraw.fraction h ha hb hd imag sum inv (eq.symm ▸ h.drawing_comm out)

theorem encoded_iff_multiplied {z : GaussianCode} :
    PointEncoded Q e f i z x ↔
      ∃ re im d m s, IntegerReading Q e f z.re re ∧ IntegerReading Q e f z.im im ∧
        Numeral Q e f z.den.succ d ∧ Times Q e f i im m ∧ Plus Q e f re m s ∧
        Times Q e f d x s := by
  refine ⟨fun given => ?_,fun ⟨_,_,_,_,_,ha,hb,hd,imag,sum,prod⟩ =>
    encode_multiplied h ha hb hd imag sum prod⟩
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨a,ha⟩ := CodeDraw.literal h z.re
  obtain ⟨b,hb⟩ := CodeDraw.literal h z.im
  obtain ⟨d,hd⟩ := CodeDraw.number h z.den.succ
  obtain ⟨_,imag⟩ := p.product_exists r t (term_axis h (t:=.imag) rfl) (h.signed_axis ⟨_,hb⟩)
  obtain ⟨_,sum⟩ := p.sum_exists ho (h.signed_axis ⟨_,ha⟩) (product_axis imag)
  obtain ⟨_,_,prod,_⟩ := p.divide t (numeral_radial hd) (h.mark_nonzero ⟨_,hd⟩) sum.1
  have eq := h.code_unique (encode_multiplied h (z:=z) ha hb hd imag sum prod) given
  exact ⟨a,b,d,_,_,ha,hb,hd,imag,sum,eq ▸ prod⟩

theorem common_denominator (hx : FiniteReal Q e f x) (hy : FiniteReal Q e f y) :
    ∃ d a b, PositiveMark Q e f d ∧ LiteralPoint Q e f a ∧ LiteralPoint Q e f b ∧
      Times Q e f d x a ∧ Times Q e f d y b := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  have rx := h.real_axis hx
  have ry := h.real_axis hy
  obtain ⟨_,_,u,l,ux⟩ := hx
  obtain ⟨_,_,v,k,vy⟩ := hy
  obtain ⟨_,uv⟩ := p.product_exists r t u.axis v.axis
  obtain ⟨_,vl⟩ := p.product_exists r t v.axis (product_axis ux)
  obtain ⟨_,uk⟩ := p.product_exists r t u.axis (product_axis vy)
  obtain ⟨_,dx⟩ := p.product_exists r t (product_axis uv) rx
  obtain ⟨_,dy⟩ := p.product_exists r t (product_axis uv) ry
  exact ⟨_,_,_,h.mark_product u v uv,h.signed_product v.literal l vl,
    h.signed_product u.literal k uk,
    p.mul_assoc r t h.no_box (h.drawing_comm uv) ux dx vl ▸ dx,
    p.mul_assoc r t h.no_box uv vy dy uk ▸ dy⟩

theorem complete_code (g : Drawn Q e f i x) : ∃ z, PointEncoded Q e f i z x := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,_,_,ha,hb,ib,sum⟩ := h.finite_gaussian g
  obtain ⟨d,_,_,⟨n,hd⟩,⟨j,hj⟩,⟨k,hk⟩,da,db⟩ := common_denominator h ha hb
  have rd := numeral_radial hd
  obtain ⟨_,im⟩ := p.product_exists r t (term_axis h (t:=.imag) rfl) (product_axis db)
  obtain ⟨_,cd⟩ := p.product_exists r t (product_axis ib) rd
  obtain ⟨_,dx⟩ := p.product_exists r t rd sum.1
  have eq := p.mul_assoc r t h.no_box ib (h.drawing_comm db) cd im
  have add := p.left_dist r t h.no_box sum da (h.drawing_comm cd) dx
  exact ⟨⟨j,k,n⟩,encode_multiplied h hj hk hd (eq.symm ▸ im) add dx⟩

theorem drawn_iff_encoded :
    Drawn Q e f i x ↔ ∃ z, PointEncoded Q e f i z x :=
  ⟨complete_code h,fun ⟨_,term,_,draw⟩ => ⟨term,draw⟩⟩

#print axioms encode_multiplied
#print axioms encoded_iff_multiplied
#print axioms common_denominator
#print axioms complete_code
#print axioms drawn_iff_encoded
end Concise.NativeIncidenceDiagram.LocalBook.Profile
