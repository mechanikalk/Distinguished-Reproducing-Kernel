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

structure Basic (Q : X → X → Prop) (e f i : X) : Prop where
  panel : ReciprocalPanel Q e f i
  fresh : NoReturn Q e
  turn : ∃ j, Opposite Q e f i j ∧ Q i j

def CodeView (Q : X → X → Prop) (e f i : X) (z : GaussianCode) (x : X) :=
  ∃ re im d m s, IntegerReading Q e f z.re re ∧ IntegerReading Q e f z.im im ∧
    Numeral Q e f z.den.succ d ∧ Times Q e f i im m ∧ Plus Q e f re m s ∧
    Times Q e f d x s

namespace Basic
variable (h : Basic Q e f i)
include h

theorem no_box : ¬ Box Q := h.panel.no_box

theorem ground : ¬ Box Q ∧ PencilMoves Q e f ∧ Reflection Q e f i ∧ Projection Q e f ∧ True :=
  ⟨h.no_box,h.panel.moves,h.panel.reflection,h.panel.projection,True.intro⟩

theorem drawing_comm (m : Times Q e f x y z) : Times Q e f y x z := h.panel.drawing_comm m

theorem symmetric (x y : X) : Q x y ↔ Q y x := h.panel.symmetric x y

theorem frame : Axis.Frame Q e f i :=
  ⟨h.no_box,h.panel.moves,h.panel.reflection,h.panel.projection,h.panel.freshness.mp h.fresh⟩

theorem number (n : Nat) : ∃ x, Numeral Q e f n x := Axis.number h.frame n

theorem unit_number : Numeral Q e f 1 e := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  exact ⟨o,ho,p.commute ho (p.plus_zero (.inl rfl) ho)⟩

theorem positive_unit : PositiveMark Q e f e := ⟨0,h.unit_number⟩

theorem mark_nonzero (m : PositiveMark Q e f x) : ¬ Origin Q x := by
  obtain ⟨_,_,g,t⟩ := m
  exact h.frame.fresh _ _ (Axis.Mark.of_numeral g) t

theorem positive_mark_iff (x : X) : (Projective.Mark Q e x ∧ ¬ Origin Q x) ↔ PositiveMark Q e f x := by
  refine ⟨?_,fun m => ⟨(h.panel.axis_marks _).mpr (by obtain ⟨_,g⟩ := m; exact Axis.Mark.of_numeral g),h.mark_nonzero m⟩⟩
  rintro ⟨m,nz⟩
  obtain ⟨k,g⟩ := ((h.panel.axis_marks _).mp m).numeral
  cases k with
  | zero => exact False.elim (nz g)
  | succ k => exact ⟨k,g⟩

theorem positive_iff (x : X) : Flow.Positive Q e x ↔ PositiveRatio Q e f x :=
  exists_congr fun d => exists_congr fun a => and_congr (h.positive_mark_iff d)
    (and_congr (h.positive_mark_iff a) (h.panel.times_iff d x a))

theorem literal (j : Int) : ∃ x, IntegerReading Q e f j x := by
  cases j with
  | ofNat n => exact h.number n
  | negSucc n =>
    obtain ⟨a,g⟩ := h.number n.succ
    obtain ⟨o,ho⟩ := h.panel.reflection.origin
    obtain ⟨b,s⟩ := h.panel.moves.solve ho (numeral_radial g) (zero_axis ho)
    exact ⟨b,a,g,o,ho,s⟩

theorem signed_axis (a : LiteralPoint Q e f x) : Radial Q e x := by
  obtain ⟨j,k⟩ := a
  cases j with
  | ofNat n => exact numeral_radial (n:=n) k
  | negSucc n =>
    obtain ⟨_,_,_,ho,g⟩ := k
    exact ((h.panel.moves.vertical ho).mpr g).axes.2.1

theorem opposite_single (a : Opposite Q e f x y) (b : Opposite Q e f x z) : y=z := by
  obtain ⟨_,o,s⟩ := a
  obtain ⟨_,p,t⟩ := b
  exact h.panel.moves.cancel o s (h.panel.moves.zero_unique p o ▸ t)

theorem lit_single {j : Int} (a : IntegerReading Q e f j x) (b : IntegerReading Q e f j y) : x=y := by
  cases j with
  | ofNat n => exact (Axis.numeral_iff h.frame (m:=n) (n:=n) a b).mpr rfl
  | negSucc n =>
    obtain ⟨_,u,a⟩ := a
    obtain ⟨_,v,b⟩ := b
    obtain rfl := (Axis.numeral_iff h.frame u v).mpr rfl
    exact h.opposite_single a b

theorem int_single {A : IntegerTerm} (a : IntegerTerm.Draw Q e f A x)
    (b : IntegerTerm.Draw Q e f A y) : x=y := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  induction A generalizing x y with
  | lit j => exact h.lit_single (j:=j) a b
  | nat n => exact (Axis.numeral_iff h.frame (m:=n) (n:=n) a b).mpr rfl
  | one => exact (show x=e from a).trans (show y=e from b).symm
  | neg _ ih =>
    obtain ⟨_,u,g⟩ := a
    obtain ⟨_,v,k⟩ := b
    exact h.opposite_single (ih u v ▸ g) k
  | add _ _ l m | mul _ _ l m | sub _ _ l m =>
    obtain ⟨_,u,_,w,g⟩ := a
    obtain ⟨_,v,_,z,k⟩ := b
    obtain rfl := l u v
    obtain rfl := m w z
    first | exact p.single ho g k | exact (p.full_rays r pr).single g k | exact p.cancel ho g k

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


theorem clear_sum (ax : Times Q e f a x u) (by' : Times Q e f b y v)
    (add : Plus Q e f x y z) (ab : Times Q e f a b c) (bu : Times Q e f b u t)
    (av : Times Q e f a v w) (sum : Plus Q e f t w o) : Times Q e f c z o := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have q := ((p.vertical ho).mpr add).axes
  obtain ⟨_,cx⟩ := p.product_exists r s (product_axis ab) q.1
  obtain ⟨_,cy⟩ := p.product_exists r s (product_axis ab) q.2.1
  obtain ⟨_,cz⟩ := p.product_exists r s (product_axis ab) add.1
  have ct := p.mul_assoc r s h.no_box (h.drawing_comm ab) ax cx bu ▸ cx
  have cw := p.mul_assoc r s h.no_box ab by' cy av ▸ cy
  exact p.single ho (p.left_dist r s h.no_box add ct cw cz) sum ▸ cz

theorem clear_product (ax : Times Q e f a x u) (by' : Times Q e f b y v)
    (mul : Times Q e f x y z) (ab : Times Q e f a b c)
    (uv : Times Q e f u v w) : Times Q e f c z w := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  have rx : Radial Q e x := by obtain ⟨_,_,g,_⟩ := mul; exact g.1
  have ry : Radial Q e y := by obtain ⟨_,_,_,g,_⟩ := mul; exact g.2.1
  have rb : Radial Q e b := by obtain ⟨_,_,g,_⟩ := by'; exact g.1
  obtain ⟨_,cx⟩ := p.product_exists r s (product_axis ab) rx
  obtain ⟨_,bu⟩ := p.product_exists r s rb (product_axis ax)
  obtain ⟨_,cy⟩ := p.product_exists r s (product_axis cx) ry
  obtain ⟨_,cz⟩ := p.product_exists r s (product_axis ab) (product_axis mul)
  have eq := p.mul_assoc r s h.no_box (h.drawing_comm ab) ax cx bu
  have ub := h.drawing_comm (eq.symm ▸ bu : Times Q e f b u _)
  have first := p.mul_assoc r s h.no_box cx mul cy cz
  have last := p.mul_assoc r s h.no_box ub by' cy uv
  exact first.symm.trans last ▸ cz


end Basic
#print axioms Basic.int_single
#print axioms Basic.square
#print axioms Basic.imag_norm
#print axioms Basic.positive_iff
#print axioms Basic.clear_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
