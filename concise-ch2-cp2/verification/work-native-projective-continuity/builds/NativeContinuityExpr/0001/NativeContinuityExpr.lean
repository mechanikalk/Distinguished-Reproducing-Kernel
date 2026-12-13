import NativeContinuityExprNorm
import NativeContinuitySigned

/-! A finite expression gives a scalar with signed ratio components.
The squared norm is zero or a positive ratio. This supplies both
a bound and the positive denominator for the next mate operation. -/
set_option genInjectivity false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
open Seed Direction
open Flow (Positive)
open NativeIncidencePlane (Origin Radial Plus Times Opposite)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c n u v : X}

def RatioPair (Q : X → X → Prop) (e f i x : X) :=
  ∃ a b c, SignedRatio Q e a ∧ SignedRatio Q e b ∧
    Times Q e f i b c ∧ Plus Q e f a c x

variable (m : Mobile Q e f i) (t : Basis.Turning Q e f i)
include m

theorem ratio_pair_add (hx : RatioPair Q e f i x) (hy : RatioPair Q e f i y)
    (xy : Plus Q e f x y z) : RatioPair Q e f i z := by
  obtain ⟨hb,p,r,s⟩ := m.panel.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,a,b,ib,u⟩ := hx
  obtain ⟨_,_,_,c,d,id',v⟩ := hy
  obtain ⟨_,ac⟩ := p.sum_exists ho (sr_axis m a) (sr_axis m c)
  obtain ⟨_,bd⟩ := p.sum_exists ho (sr_axis m b) (sr_axis m d)
  have ri := ((m.panel.times_iff _ _ _).mpr ib).1
  obtain ⟨_,mul⟩ := p.product_exists r s ri bd.1
  exact ⟨_,_,_,sr_add m a c ac,sr_add m b d bd,mul,
    Direction.Interpolation.crossed m.panel u v ac (p.left_dist r s hb bd ib id' mul) xy⟩

theorem ratio_pair_scale (hx : RatioPair Q e f i x) (hv : SignedRatio Q e v)
    (prod : Times Q e f v x y) : RatioPair Q e f i y := by
  obtain ⟨hb,p,r,s⟩ := m.panel.toPanel
  obtain ⟨_,_,_,a,b,ib,sum⟩ := hx
  have rv := sr_axis m hv
  have ri := ((m.panel.times_iff _ _ _).mpr ib).1
  obtain ⟨_,av⟩ := p.product_exists r s (sr_axis m a) rv
  obtain ⟨_,bv⟩ := p.product_exists r s (sr_axis m b) rv
  obtain ⟨_,ibv⟩ := p.product_exists r s (product_axis ib) rv
  obtain ⟨_,mul⟩ := p.product_exists r s ri (product_axis bv)
  have eq := p.mul_assoc r s hb ib bv ibv mul
  exact ⟨_,_,_,sr_mul m a hv av,sr_mul m b hv bv,mul,
    p.right_dist r s hb sum av (eq ▸ ibv) (m.panel.drawing_comm prod)⟩

include t

theorem ratio_pair_real (hx : SignedRatio Q e x) : RatioPair Q e f i x := by
  obtain ⟨o,ho⟩ := m.tests.origin
  obtain ⟨_,ci,_⟩ := t.imag_unit
  exact ⟨x,o,o,hx,.inl ho,m.panel.mul_zero ci.1 ho,m.panel.moves.plus_zero (sr_axis m hx) ho⟩

theorem ratio_pair_norm (hx : RatioPair Q e f i x) :
    ∃ n, NormGraph Q e f x n ∧ (Origin Q n ∨ Positive Q e n) := by
  obtain ⟨_,p,r,s⟩ := m.panel.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,_,a,b,ib,u⟩ := hx
  obtain ⟨_,aa⟩ := p.product_exists r s (sr_axis m a) (sr_axis m a)
  obtain ⟨_,bb⟩ := p.product_exists r s (sr_axis m b) (sr_axis m b)
  obtain ⟨_,sum⟩ := p.sum_exists ho (product_axis aa) (product_axis bb)
  exact ⟨_,t.imag_norm (sr_fixed m a) (sr_fixed m b) ib u aa bb sum,
    ratio_sum m (sr_square m a aa) (sr_square m b bb) sum⟩

theorem ratio_pair_mate (hx : RatioPair Q e f i x) (mate : Mate Q e x y) :
    RatioPair Q e f i y := by
  obtain ⟨_,p,r,s⟩ := m.panel.toPanel
  obtain ⟨_,nx,n⟩ := ratio_pair_norm m t hx
  rcases n with zero|pos
  · obtain ⟨_,cx,xx⟩ := nx
    have ox := (p.norm_zero r s cx (m.panel.drawing_comm xx)).mp zero
    exact ratio_pair_real m t (.inl (mate.2.2.resolve_right (ox y)).2)
  obtain ⟨_,_,_,inv,_⟩ := p.right_inverse r s (pos_axis m pos) (pos_nonzero m pos)
  obtain ⟨_,op,prod⟩ := mate_factor m.panel nx mate (pos_nonzero m pos) inv
  exact ratio_pair_scale m hx (sr_neg m (.inr (.inl (pos_inv m pos inv))) op) prod

theorem site_ratio_pair (g : Site Q e i x) : RatioPair Q e f i x := by
  refine g (RatioPair Q e f i) (fun _ ho => ratio_pair_real m t (.inl ho))
    (ratio_pair_real m t (.inr (.inl (pos_unit m)))) ?_ ?_
  · obtain ⟨o,ho⟩ := m.tests.origin
    obtain ⟨_,ci,_⟩ := t.imag_unit
    exact ⟨o,e,i,.inl ho,.inr (.inl (pos_unit m)),m.panel.moves.times_one m.panel.reflection ci.1,
      m.panel.moves.commute ho (m.panel.moves.plus_zero ci.1 ho)⟩
  · rintro _ _ _ hx hy ⟨_,mate,add⟩
    exact ratio_pair_add m hx (ratio_pair_mate m t hy mate) ((m.panel.plus_iff _ _ _).mp add)

theorem site_finite (g : Site Q e i x) : Finite Q e f x := by
  obtain ⟨_,nx,n⟩ := ratio_pair_norm m t (site_ratio_pair m t g)
  exact ratio_bound m nx n

theorem expr_finite {a : Seed.Expr} (g : a.Value Q e i x) : Finite Q e f x :=
  site_finite m t (site_iff_expr.mpr ⟨a,g⟩)

#print axioms RatioPair
#print axioms ratio_pair_add
#print axioms ratio_pair_scale
#print axioms ratio_pair_real
#print axioms ratio_pair_norm
#print axioms ratio_pair_mate
#print axioms site_ratio_pair
#print axioms site_finite
#print axioms expr_finite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Continuity
