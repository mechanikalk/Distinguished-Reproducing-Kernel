import NativeFlowDual

/-! Finite projective data upstream of any convergence principle.
The two ends of an opposite pair must be incident. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

structure Turning (Q : X → X → Prop) (e f i : X) : Prop where
  panel : ReciprocalPanel Q e f i
  turn : ∃ j, Opposite Q e f i j ∧ Q i j

namespace Turning
variable (h : Turning Q e f i)
include h

theorem no_box : ¬ Box Q := h.panel.no_box

theorem ground : ¬ Box Q ∧ PencilMoves Q e f ∧ Reflection Q e f i ∧ Projection Q e f ∧ True :=
  ⟨h.no_box,h.panel.moves,h.panel.reflection,h.panel.projection,True.intro⟩

theorem drawing_comm (m : Times Q e f x y z) : Times Q e f y x z := h.panel.drawing_comm m

theorem symmetric (x y : X) : Q x y ↔ Q y x := h.panel.symmetric x y

theorem opposite_single (a : Opposite Q e f x y) (b : Opposite Q e f x z) : y=z := by
  obtain ⟨_,o,s⟩ := a
  obtain ⟨_,p,t⟩ := b
  exact h.panel.moves.cancel o s (h.panel.moves.zero_unique p o ▸ t)

theorem times_zero (rx : Radial Q e x) (ho : Origin Q o) : Times Q e f x o o :=
  ⟨x,e,h.panel.moves.on_axis rx ho,h.panel.moves.on_axis (.inl rfl) ho,rx⟩

theorem square : ∃ j, Opposite Q e f e j ∧ Times Q e f i i j := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨j,neg,c⟩ := (p.drawings r (p.full_rays r t)).reverseImag
  obtain ⟨_,opp,edge⟩ := h.turn
  obtain rfl := h.opposite_single neg opp
  obtain ⟨v,m,g⟩ := ((p.conj_involutive r t h.no_box c).2.2 i c.1).mp edge
  exact ⟨v,g,m⟩

theorem imag_unit : ∃ j, Conjugate Q e f i j ∧ Opposite Q e f i j ∧ Times Q e f i j e := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨j,⟨o,ho,opp⟩,cj⟩ := (p.drawings r (p.full_rays r pr)).reverseImag
  obtain ⟨_,⟨_,hz,neg⟩,ii⟩ := h.square
  obtain ⟨_,ij⟩ := p.product_exists r pr cj.1 cj.2.1
  have sum := p.left_dist r pr h.no_box opp ii ij (h.times_zero cj.1 ho)
  have eq := p.cancel ho sum (p.commute ho (p.zero_unique hz ho ▸ neg))
  exact ⟨j,cj,⟨o,ho,opp⟩,eq ▸ ij⟩

theorem imag_term (cb : Conjugate Q e f b b) (ib : Times Q e f i b c)
    (nb : Times Q e f b b v) :
    ∃ d, Conjugate Q e f c d ∧ Opposite Q e f c d ∧ Times Q e f c d v := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,cj,⟨o,ho,opp⟩,ij⟩ := h.imag_unit
  obtain ⟨d,cd⟩ := p.conjugate_exists r (product_axis ib)
  have jb := (p.conj_times r cj cb cd).mp ib
  have neg := p.right_dist r pr h.no_box opp ib jb (h.drawing_comm (h.times_zero cb.1 ho))
  obtain ⟨_,prod⟩ := p.product_exists r pr cd.1 cd.2.1
  have det := p.norm_scale r pr h.no_box h.drawing_comm cj cb cd ib ij nb prod
  have eq := (p.full_rays r pr).single det (p.one_times (product_axis nb))
  exact ⟨d,cd,⟨o,ho,neg⟩,eq ▸ prod⟩

theorem real_plus_skew (ca : Conjugate Q e f a a) (cd : Conjugate Q e f c d)
    (neg : Opposite Q e f c d) (sum : Plus Q e f a c x) (na : Times Q e f a a u)
    (nc : Times Q e f c d v) (tot : Plus Q e f u v w) : NormGraph Q e f x w := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho,opp⟩ := neg
  obtain ⟨_,cx⟩ := p.conjugate_exists r sum.1
  have star := (p.conj_plus r ca cd cx).mp sum
  obtain ⟨_,ac⟩ := p.product_exists r pr ca.1 cd.1
  obtain ⟨_,ad⟩ := p.product_exists r pr ca.1 cd.2.1
  obtain ⟨_,lhs⟩ := p.product_exists r pr ca.1 star.1
  obtain ⟨_,rhs⟩ := p.product_exists r pr cd.1 star.1
  obtain ⟨_,full⟩ := p.product_exists r pr sum.1 star.1
  have left := p.left_dist r pr h.no_box star na ad lhs
  have right := p.left_dist r pr h.no_box star (h.drawing_comm ac) nc rhs
  have both := p.right_dist r pr h.no_box sum lhs rhs full
  have cancel := p.left_dist r pr h.no_box opp ac ad (h.times_zero ca.1 ho)
  obtain ⟨_,tmp⟩ := p.sum_exists ho (product_axis ac) left.1
  have li := p.add_assoc r pr h.no_box left (p.commute ho cancel)
    (p.commute ho tmp) (p.plus_zero (product_axis na) ho)
  have eq := p.single ho (p.regroup r pr h.no_box (p.commute ho right) (li ▸ tmp)
    (p.commute ho both)) (p.commute ho tot)
  exact ⟨_,cx,h.drawing_comm (eq ▸ full)⟩

theorem imag_norm (ca : Conjugate Q e f a a) (cb : Conjugate Q e f b b)
    (ib : Times Q e f i b c) (sum : Plus Q e f a c x)
    (na : Times Q e f a a u) (nb : Times Q e f b b v) (tot : Plus Q e f u v w) :
    NormGraph Q e f x w := by
  obtain ⟨_,cd,neg,nc⟩ := h.imag_term cb ib nb
  exact h.real_plus_skew ca cd neg sum na nc tot


end Turning
#print axioms Turning.square
#print axioms Turning.imag_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
