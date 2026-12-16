import NativeFlowRootStream

/-! Rational targets moving with the given modulus have a common real
square root in the limit. Each pair of simultaneous endpoints multiplies
to the corresponding resampled target exactly. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open Seed.Root (distribute associate interchange permute)

open NativeIncidencePlane (Origin Radial Conjugate Times Numeral)
open PencilMoves (product_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i x y z : X}
variable {A D F : Nat → Nat} {Z : Nat → X}

namespace Moving
variable (h : Three Q e f i)
include h

theorem numeral_pos {n : Nat} (pos : 0 < n) (num : Numeral Q e f n x) : ¬ Origin Q x := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl _ pos)
  | succ k => exact h.mark_nonzero ⟨k,num⟩

theorem exact_product {a d k : Nat} (g : Interval a d k) (pd : 0 < d)
    (lo : PointEncoded Q e f i (Root.realCode g.lo g.den) x)
    (hi : PointEncoded Q e f i (Root.realCode g.hi g.den) y)
    (target : PointEncoded Q e f i (Root.realCode a d) z) :
    Conjugate Q e f x x ∧ Times Q e f x y z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨s,hs⟩ := CodeDraw.number h g.den
  obtain ⟨rx,l,hl,sx⟩ := Root.fraction h g.positive hs lo
  obtain ⟨ry,u,hu,sy⟩ := Root.fraction h g.positive hs hi
  obtain ⟨b,hb⟩ := CodeDraw.number h d
  obtain ⟨_,c,hc,bz⟩ := Root.fraction h pd hb target
  obtain ⟨t,ht,ss⟩ := PairReading.numeral_mul h hs hs
  obtain ⟨q,hq,lu⟩ := PairReading.numeral_mul h hl hu
  obtain ⟨m,hm,qb⟩ := PairReading.numeral_mul h hq hb
  obtain ⟨n,hn,ct⟩ := PairReading.numeral_mul h hc ht
  have mn := (Axis.numeral_iff (Axis.from_pressure (pressure_iff.mpr h)) hm hn).mpr g.product
  obtain ⟨w,xy⟩ := p.product_exists r pr (h.real_axis rx) (h.real_axis ry)
  have tw := Root.scaled h ss sx sy lu xy
  obtain ⟨_,bw⟩ := p.product_exists r pr (numeral_radial hb) (product_axis xy)
  obtain ⟨_,tb⟩ := p.product_exists r pr (numeral_radial ht) (numeral_radial hb)
  obtain ⟨_,vw⟩ := p.product_exists r pr (product_axis tb) (product_axis xy)
  obtain ⟨_,tr⟩ := p.product_exists r pr (numeral_radial ht) (product_axis bw)
  have em := p.mul_assoc r pr h.no_box (h.drawing_comm tb) tw vw (h.drawing_comm qb)
  have et := p.mul_assoc r pr h.no_box tb bw vw tr
  have same := (et.symm.trans em).trans mn
  have rays := p.full_rays r pr
  have nt := numeral_pos h (Nat.mul_pos g.positive g.positive) ht
  have eq := cancel_factor rays nt (same ▸ tr) (h.drawing_comm ct)
  have wz := cancel_factor rays (numeral_pos h pd hb) (eq ▸ bw) bz
  exact ⟨h.real_conj rx,wz ▸ xy⟩

#print axioms numeral_pos
#print axioms exact_product
end Moving

theorem moving_square (h : Three Q e f i) (uni : Uniform Q e f i)
    (pos : ∀ n, 0 < D n) (ge : ∀ n, D n ≤ A n) (speed : Modulus A D F)
    (l : PointRapidTo Q e f i Z z)
    (drawn : ∀ n, PointEncoded Q e f i (Root.realCode (A n) (D n)) (Z n)) :
    ∃ x, Conjugate Q e f x x ∧ Times Q e f x x z := by
  obtain ⟨u,v,x,ru,rv,t⟩ := Moving.coupled pos ge h uni speed
  have eta := Root.reindex h l (Moving.index F) (Moving.late F)
  have pointwise := fun k => Moving.exact_product h (Moving.window pos ge F k) (pos _)
    (t k).1 (t k).2 (drawn (Moving.index F k))
  exact ⟨x,h.point.limits.conjugate ru ru (fun k => (pointwise k).1),
    h.point.limits.times ru rv eta (fun k => (pointwise k).2)⟩

#print axioms moving_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
