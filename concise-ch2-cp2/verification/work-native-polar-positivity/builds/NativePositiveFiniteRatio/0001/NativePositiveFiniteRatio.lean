import NativePositiveFiniteAxis

/-! Denominator arithmetic in relations. After moving both points
to one positive scale, distributivity and associativity clear
an arbitrary sum and product. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram.LocalBook.Three
open NativeIncidencePlane (Origin Radial Plus Times Opposite)
open PencilMoves (product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i a b c x y z t u v w o : X}
variable (h : Three Q e f i)
include h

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

theorem ratio_axis (hx : PositiveRatio Q e f x) : Radial Q e x := by
  obtain ⟨_,_,d,a,t⟩ := hx
  exact h.real_axis ⟨_,_,d,a.literal,t⟩

theorem ratio_sum (hx : PositiveRatio Q e f x) (hy : PositiveRatio Q e f y)
    (g : Plus Q e f x y z) : PositiveRatio Q e f z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,a,u,ax⟩ := hx
  obtain ⟨_,_,b,v,by'⟩ := hy
  obtain ⟨_,ab⟩ := p.product_exists r s a.axis b.axis
  obtain ⟨_,bu⟩ := p.product_exists r s b.axis u.axis
  obtain ⟨_,av⟩ := p.product_exists r s a.axis v.axis
  obtain ⟨_,sum⟩ := p.sum_exists ho (product_axis bu) (product_axis av)
  exact ⟨_,_,h.mark_product a b ab,
    h.mark_sum (h.mark_product b u bu) (h.mark_product a v av) sum,
    h.clear_sum ax by' g ab bu av sum⟩

theorem ratio_product (hx : PositiveRatio Q e f x) (hy : PositiveRatio Q e f y)
    (g : Times Q e f x y z) : PositiveRatio Q e f z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,_,a,u,ax⟩ := hx
  obtain ⟨_,_,b,v,by'⟩ := hy
  obtain ⟨_,ab⟩ := p.product_exists r s a.axis b.axis
  obtain ⟨_,uv⟩ := p.product_exists r s u.axis v.axis
  exact ⟨_,_,h.mark_product a b ab,h.mark_product u v uv,h.clear_product ax by' g ab uv⟩

theorem positive_sum (hx : PositiveRatio Q e f x) (hy : NonnegRatio Q e f y)
    (g : Plus Q e f x y z) : PositiveRatio Q e f z := by
  obtain ⟨_,p,_,_,_⟩ := h.ground
  rcases hy with ho|hy
  · exact p.single ho (p.plus_zero (h.ratio_axis hx) ho) g ▸ hx
  · exact h.ratio_sum hx hy g

theorem nonneg_sum (hx : NonnegRatio Q e f x) (hy : NonnegRatio Q e f y)
    (g : Plus Q e f x y z) : NonnegRatio Q e f z := by
  obtain ⟨_,p,_,_,_⟩ := h.ground
  rcases hx with ho|hx
  · have ry := ((p.vertical ho).mpr g).axes.2.1
    exact p.single ho (p.commute ho (p.plus_zero ry ho)) g ▸ hy
  · exact .inr (h.positive_sum hx hy g)

#print axioms clear_sum
#print axioms clear_product
#print axioms ratio_axis
#print axioms ratio_sum
#print axioms ratio_product
#print axioms positive_sum
#print axioms nonneg_sum
end Concise.NativeIncidenceDiagram.LocalBook.Three
