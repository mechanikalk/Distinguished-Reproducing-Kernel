import NativePolarLawSolution

/-! Conjugation negates the imaginary summand. Its product with
the original summand is the real square. The mixed terms cancel
pairwise, giving the two-square identity inside the radial graph. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram.LocalBook.Three
open NativeIncidencePlane (Radial Origin Opposite Conjugate Times Plus)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i a b c d x u v w : X}

private theorem times_zero (p : PencilMoves Q e f) (rx : Radial Q e x) (ho : Origin Q a) :
    Times Q e f x a a := ⟨_,_,p.on_axis rx ho,p.on_axis (.inl rfl) ho,rx⟩

variable (h : Three Q e f i)
include h

theorem imag_unit : ∃ j, Conjugate Q e f i j ∧ Opposite Q e f i j ∧ Times Q e f i j e := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨j,⟨o,ho,opp⟩,cj⟩ := h.point.finite.reverseImag
  obtain ⟨_,⟨_,hz,neg⟩,ii⟩ := h.square
  obtain ⟨_,ij⟩ := p.product_exists r pr cj.1 cj.2.1
  have sum := p.left_dist r pr h.no_box opp ii ij (times_zero p cj.1 ho)
  have eq := p.cancel ho sum (p.commute ho (p.zero_unique hz ho ▸ neg))
  exact ⟨j,cj,⟨o,ho,opp⟩,eq ▸ ij⟩

theorem imag_term (cb : Conjugate Q e f b b) (ib : Times Q e f i b c)
    (nb : Times Q e f b b v) :
    ∃ d, Conjugate Q e f c d ∧ Opposite Q e f c d ∧ Times Q e f c d v := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,cj,⟨o,ho,opp⟩,ij⟩ := h.imag_unit
  obtain ⟨d,cd⟩ := p.conjugate_exists r (product_axis ib)
  have jb := (p.conj_times r cj cb cd).mp ib
  have neg := p.right_dist r pr h.no_box opp ib jb (h.drawing_comm (times_zero p cb.1 ho))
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
  have cancel := p.left_dist r pr h.no_box opp ac ad (times_zero p ca.1 ho)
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

#print axioms imag_unit
#print axioms imag_term
#print axioms real_plus_skew
#print axioms imag_norm
end Concise.NativeIncidenceDiagram.LocalBook.Three
