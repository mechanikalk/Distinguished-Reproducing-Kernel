import NativeSeedPositiveAxis
import NativeSeedPositiveRootStream

/-! Uniform drawing of the integer-indexed samples supplies a real square
root for every positive mark. Only the common-limit multiplication and
conjugation tests are used once the interval bounds have been checked. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Conjugate Pairing Numeral)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c o u v : X}

namespace Root
variable (h : Three Q e f i)
include h

theorem fraction {n s : Nat} {d : X} (positive : 0 < s) (hd : Numeral Q e f s d)
    (enc : PointEncoded Q e f i (realCode n s) x) :
    FiniteReal Q e f x ∧ ∃ a, Numeral Q e f n a ∧ Times Q e f d x a := by
  cases s with
  | zero => exact False.elim (Nat.lt_irrefl _ positive)
  | succ k =>
    obtain ⟨_,p,r,pr,_⟩ := h.ground
    obtain ⟨o,ho⟩ := r.origin
    obtain ⟨a,ha⟩ := CodeDraw.number h n
    have nz := h.mark_nonzero ⟨k,hd⟩
    obtain ⟨y,_,prod,_⟩ := p.divide pr (numeral_radial hd) nz (numeral_radial ha)
    have ri := PencilMoves.drawn_axis r ⟨.imag,(rfl : i=i)⟩
    have ey : PointEncoded Q e f i (realCode n k.succ) y :=
      encode_multiplied h (a:=a) (b:=o) ha ho hd (CodeDraw.times_zero h ri ho)
        (p.plus_zero (numeral_radial ha) ho) prod
    have eq := h.code_unique ey enc
    exact ⟨⟨d,a,⟨k,hd⟩,⟨.ofNat n,ha⟩,eq ▸ prod⟩,a,ha,eq ▸ prod⟩

theorem scaled {d t : X} (dd : Times Q e f d d t) (dx : Times Q e f d x a)
    (dy : Times Q e f d y b) (ab : Times Q e f a b c) (xy : Times Q e f x y z) :
    Times Q e f t z c := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  have ra : Radial Q e d ∧ Radial Q e x := by
    obtain ⟨_,_,g,j,_⟩ := dx
    exact ⟨g.1,j.2.1⟩
  obtain ⟨_,xb⟩ := p.product_exists r pr ra.2 (product_axis dy)
  obtain ⟨_,dz⟩ := p.product_exists r pr ra.1 (product_axis xy)
  obtain ⟨_,tz⟩ := p.product_exists r pr (product_axis dd) (product_axis xy)
  obtain ⟨_,dw⟩ := p.product_exists r pr ra.1 (product_axis dz)
  have e1 := p.mul_assoc r pr h.no_box dy (h.drawing_comm xy)
    (h.drawing_comm xb) dz
  have e2 := p.mul_assoc r pr h.no_box dx (e1 ▸ xb) ab dw
  have e3 := p.mul_assoc r pr h.no_box dd dz tz dw
  exact (e3.trans e2.symm) ▸ tz

theorem exact_product {m k : Nat} (g : Bracket m k) (num : Numeral Q e f m a)
    (lo : PointEncoded Q e f i (realCode g.lo g.den) x)
    (hi : PointEncoded Q e f i (realCode g.hi g.den) y) :
    Conjugate Q e f x x ∧ Times Q e f x y a := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨d,hd⟩ := CodeDraw.number h g.den
  obtain ⟨rx,l,hl,dx⟩ := fraction h g.positive hd lo
  obtain ⟨ry,u,hu,dy⟩ := fraction h g.positive hd hi
  obtain ⟨t,ht,dd⟩ := PairReading.numeral_mul h hd hd
  obtain ⟨c,hc,lu⟩ := PairReading.numeral_mul h hl hu
  obtain ⟨b,hb,at'⟩ := PairReading.numeral_mul h num ht
  have eq := (Axis.numeral_iff (Axis.from_pressure (pressure_iff.mpr h)) hc hb).mpr g.product
  obtain ⟨z,xy⟩ := p.product_exists r pr (h.real_axis rx) (h.real_axis ry)
  have pos := Nat.mul_pos g.positive g.positive
  have nt : ¬ Origin Q t := by
    have gen : ∀ {n}, 0 < n → Numeral Q e f n t → ¬ Origin Q t := by
      intro n pn num
      cases n with
      | zero => exact False.elim (Nat.lt_irrefl _ pn)
      | succ k => exact h.mark_nonzero ⟨k,num⟩
    exact gen pos ht
  have same := PencilMoves.cancel_factor (p.full_rays r pr) nt (scaled h dd dx dy lu xy)
    (eq.symm ▸ h.drawing_comm at')
  exact ⟨h.real_conj rx,same ▸ xy⟩

#print axioms fraction
#print axioms scaled
#print axioms exact_product
end Root

theorem uniform_square (h : Three Q e f i) (uni : Uniform Q e f i)
    {m : Nat} (num : Numeral Q e f m.succ a) :
    ∃ x, Conjugate Q e f x x ∧ Times Q e f x x a := by
  obtain ⟨u,v,x,ru,rv,t⟩ := Root.coupled h uni m
  have pointwise := fun k => Root.exact_product h (Root.bracket m k) num (t k).1 (t k).2
  exact ⟨x,h.point.limits.conjugate ru ru (fun k => (pointwise k).1),
    h.point.limits.times ru rv (Root.constant h (CodeDraw.numeral h num))
      (fun k => (pointwise k).2)⟩

theorem uniform_mark_norms (h : Three Q e f i) (uni : Uniform Q e f i) : MarkNorms Q e f := by
  rintro a ⟨_,num⟩
  obtain ⟨x,c,m⟩ := uniform_square h uni num
  exact ⟨x,x,c,m⟩

theorem uniform_scalar_no_loop (h : Three Q e f i) (uni : Uniform Q e f i)
    (rx : Radial Q e x) : ¬ Q x x :=
  scalar_no_loop h (uniform_mark_norms h uni) x rx

theorem uniform_definite (h : Three Q e f i) (uni : Uniform Q e f i)
    (g : Pairing Q e f x x a) : Origin Q a ↔ Origin Q x :=
  scalar_definite h (uniform_mark_norms h uni) g

#print axioms uniform_square
#print axioms uniform_mark_norms
#print axioms uniform_scalar_no_loop
#print axioms uniform_definite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
