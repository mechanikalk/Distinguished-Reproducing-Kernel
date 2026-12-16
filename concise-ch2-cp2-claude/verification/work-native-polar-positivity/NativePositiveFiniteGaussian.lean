import NativePositiveFiniteReal
import NativePositiveFiniteNorm

/-! Separate real and imaginary coordinates of a finite drawing.
Multiplication by the imaginary mark switches the two coefficients
and reverses one. Multiplication by a general drawing then follows
by distributivity. Division uses the conjugate and the squared norm. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Radial Origin Plus Times Conjugate Opposite Inverse)
open PencilMoves (zero_axis drawn_axis product_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c d : X}

def FiniteGaussian (Q : X → X → Prop) (e f i x : X) :=
  ∃ a b c, FiniteReal Q e f a ∧ FiniteReal Q e f b ∧ Times Q e f i b c ∧ Plus Q e f a c x

namespace LocalBook.Three
variable (h : Three Q e f i)
include h

theorem gaussian_real (hx : FiniteReal Q e f x) : FiniteGaussian Q e f i x := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have ir := drawn_axis r ⟨.imag,(rfl : i=i)⟩
  have zero : Times Q e f i o o := ⟨i,e,p.on_axis ir ho,p.on_axis (.inl rfl) ho,ir⟩
  exact ⟨x,o,o,hx,h.real_zero ho,zero,p.plus_zero (h.real_axis hx) ho⟩

theorem gaussian_imag : FiniteGaussian Q e f i i := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have ir := drawn_axis r ⟨.imag,(rfl : i=i)⟩
  exact ⟨o,e,i,h.real_zero ho,h.real_one,p.times_one r ir,p.commute ho (p.plus_zero ir ho)⟩

theorem gaussian_add (hx : FiniteGaussian Q e f i x) (hy : FiniteGaussian Q e f i y)
    (hs : Plus Q e f x y z) : FiniteGaussian Q e f i z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have ir := drawn_axis r ⟨.imag,(rfl : i=i)⟩
  obtain ⟨_,_,_,ha,hb,ic,ax⟩ := hx
  obtain ⟨_,_,_,hd,hk,it,dy⟩ := hy
  obtain ⟨_,ad⟩ := p.sum_exists ho (h.real_axis ha) (h.real_axis hd)
  obtain ⟨_,bk⟩ := p.sum_exists ho (h.real_axis hb) (h.real_axis hk)
  obtain ⟨_,im⟩ := p.product_exists r s ir bk.1
  have ct := p.left_dist r s h.no_box bk ic it im
  obtain ⟨_,cd⟩ := p.sum_exists ho (product_axis ic) (h.real_axis hd)
  obtain ⟨_,xd⟩ := p.sum_exists ho ax.1 (h.real_axis hd)
  have acd := p.regroup r s h.no_box ax cd xd
  have cad := p.regroup r s h.no_box cd (p.commute ho ad) (p.commute ho acd)
  have txd := p.regroup r s h.no_box (p.commute ho dy) (p.commute ho xd) (p.commute ho hs)
  exact ⟨_,_,_,h.real_add ha hd ad,h.real_add hb hk bk,im,
    p.regroup r s h.no_box (p.commute ho cad) ct (p.commute ho txd)⟩

theorem gaussian_scale (hx : FiniteGaussian Q e f i x) (hy : FiniteReal Q e f y)
    (m : Times Q e f x y z) : FiniteGaussian Q e f i z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,_,_,ha,hb,ic,ax⟩ := hx
  have ir := drawn_axis r ⟨.imag,(rfl : i=i)⟩
  have ry := h.real_axis hy
  obtain ⟨_,ay⟩ := p.product_exists r s (h.real_axis ha) ry
  obtain ⟨_,by'⟩ := p.product_exists r s (h.real_axis hb) ry
  obtain ⟨_,cy⟩ := p.product_exists r s (product_axis ic) ry
  obtain ⟨_,im⟩ := p.product_exists r s ir (product_axis by')
  exact ⟨_,_,_,h.real_mul ha hy ay,h.real_mul hb hy by',
    (p.mul_assoc r s h.no_box ic by' cy im).symm ▸ im,p.right_dist r s h.no_box ax ay cy m⟩

theorem gaussian_turn (hx : FiniteGaussian Q e f i x) (m : Times Q e f i x z) :
    FiniteGaussian Q e f i z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,ha,hb,ic,ax⟩ := hx
  have ir := drawn_axis r ⟨.imag,(rfl : i=i)⟩
  obtain ⟨_,opp,ii⟩ := h.square
  obtain ⟨_,ia⟩ := p.product_exists r s ir (h.real_axis ha)
  obtain ⟨_,mb⟩ := p.product_exists r s (product_axis ii) (h.real_axis hb)
  obtain ⟨_,ipc⟩ := p.product_exists r s ir (product_axis ic)
  have nb := p.neg_one_mul r s h.no_box opp mb
  have eq := p.mul_assoc r s h.no_box ii ic mb ipc
  exact ⟨_,_,_,h.real_neg hb nb,ha,ia,
    p.commute ho (p.left_dist r s h.no_box ax ia (eq.symm ▸ ipc) m)⟩

theorem gaussian_mul (hx : FiniteGaussian Q e f i x) (hy : FiniteGaussian Q e f i y)
    (m : Times Q e f x y z) : FiniteGaussian Q e f i z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  have rx : Radial Q e x := by obtain ⟨_,_,_,_,_,_,g⟩ := hx; exact g.1
  obtain ⟨_,_,_,ha,hb,ic,ay⟩ := hy
  have ir := drawn_axis r ⟨.imag,(rfl : i=i)⟩
  obtain ⟨_,xa⟩ := p.product_exists r s rx (h.real_axis ha)
  obtain ⟨_,xi⟩ := p.product_exists r s rx ir
  obtain ⟨_,xc⟩ := p.product_exists r s rx (product_axis ic)
  obtain ⟨_,xb⟩ := p.product_exists r s (product_axis xi) (h.real_axis hb)
  have eq := p.mul_assoc r s h.no_box xi ic xb xc
  exact h.gaussian_add (h.gaussian_scale hx ha xa)
    (h.gaussian_scale (h.gaussian_turn hx (h.drawing_comm xi)) hb (eq ▸ xb))
    (p.left_dist r s h.no_box ay xa xc m)

theorem gaussian_neg (hx : FiniteGaussian Q e f i x) (neg : Opposite Q e f x z) :
    FiniteGaussian Q e f i z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  have rx : Radial Q e x := by obtain ⟨_,_,_,_,_,_,g⟩ := hx; exact g.1
  obtain ⟨_,opp,ii⟩ := h.square
  obtain ⟨_,m⟩ := p.product_exists r s rx (product_axis ii)
  obtain ⟨_,ho,k⟩ := p.mul_neg_one r s opp m
  obtain ⟨_,hz,l⟩ := neg
  exact p.cancel ho k ((p.zero_unique hz ho) ▸ l) ▸ h.gaussian_scale hx (h.real_neg h.real_one opp) m

theorem gaussian_conj (hx : FiniteGaussian Q e f i x) (star : Conjugate Q e f x z) :
    FiniteGaussian Q e f i z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,_,_,ha,hb,ic,ax⟩ := hx
  obtain ⟨_,opp,ci⟩ := h.point.finite.reverseImag
  obtain ⟨_,cc⟩ := p.conjugate_exists r (product_axis ic)
  have mul := (p.conj_times r ci (h.real_conj hb) cc).mp ic
  have add := (p.conj_plus r (h.real_conj ha) cc star).mp ax
  exact h.gaussian_add (h.gaussian_real ha)
    (h.gaussian_scale (h.gaussian_neg h.gaussian_imag opp) hb mul) add

theorem gaussian_inv (hx : FiniteGaussian Q e f i x) (inv : Inverse Q e f x z) :
    FiniteGaussian Q e f i z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have copy := hx
  obtain ⟨_,_,_,ha,hb,ic,ax⟩ := copy
  have ra := h.real_axis ha
  have rb := h.real_axis hb
  obtain ⟨_,aa⟩ := p.product_exists r s ra ra
  obtain ⟨_,bb⟩ := p.product_exists r s rb rb
  obtain ⟨u,sum⟩ := p.sum_exists ho (product_axis aa) (product_axis bb)
  have ru := h.real_add (h.real_mul ha ha aa) (h.real_mul hb hb bb) sum
  obtain ⟨_,cc,prod⟩ := h.imag_norm (h.real_conj ha) (h.real_conj hb) ic ax aa bb sum
  have xn := (p.factors_nonzero r s inv (p.unit_from_reflection r)).1
  have mu := h.drawing_comm prod
  have un : ¬ Origin Q u := fun hz => xn ((p.norm_zero r s cc mu).mp hz)
  obtain ⟨_,rv,_,vu,_⟩ := p.right_inverse r s sum.1 un
  obtain ⟨_,cv⟩ := p.product_exists r s cc.2.1 rv
  obtain ⟨_,xv⟩ := p.product_exists r s cc.1 (product_axis cv)
  have eq := p.mul_assoc r s h.no_box mu cv vu xv
  have k := cancel_factor (p.full_rays r s) xn (eq.symm ▸ xv) inv
  exact k ▸ h.gaussian_scale (h.gaussian_conj hx cc) (h.real_inv ru vu) cv

theorem finite_gaussian (hz : Drawn Q e f i z) :
    ∃ a b c, FiniteReal Q e f a ∧ FiniteReal Q e f b ∧ Times Q e f i b c ∧ Plus Q e f a c z := by
  change FiniteGaussian Q e f i z
  obtain ⟨t,w⟩ := hz
  induction t generalizing z with
  | zero => exact h.gaussian_real (h.real_zero w)
  | one => exact (show z=e from w).symm ▸ h.gaussian_real h.real_one
  | imag => exact (show z=i from w).symm ▸ h.gaussian_imag
  | neg _ ih =>
    obtain ⟨_,ha,k⟩ := w
    exact h.gaussian_neg (ih ha) k
  | add _ _ ih jh =>
    obtain ⟨_,ha,_,hb,k⟩ := w
    exact h.gaussian_add (ih ha) (jh hb) k
  | mul _ _ ih jh =>
    obtain ⟨_,ha,_,hb,k⟩ := w
    exact h.gaussian_mul (ih ha) (jh hb) k
  | inv _ ih =>
    obtain ⟨_,ha,k⟩ := w
    exact h.gaussian_inv (ih ha) k

#print axioms FiniteGaussian
#print axioms gaussian_real
#print axioms gaussian_imag
#print axioms gaussian_add
#print axioms gaussian_scale
#print axioms gaussian_turn
#print axioms gaussian_mul
#print axioms gaussian_neg
#print axioms gaussian_conj
#print axioms gaussian_inv
#print axioms finite_gaussian
end LocalBook.Three
end Concise.NativeIncidenceDiagram
