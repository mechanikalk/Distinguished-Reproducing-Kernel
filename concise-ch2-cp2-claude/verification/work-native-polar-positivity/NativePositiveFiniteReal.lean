import NativePositiveFiniteRatio
import NativePositiveFiniteLiteral

/-! Finite real coefficients are signed literals divided by positive
marks. Closure and nonnegativity of squares follow by clearing the
denominators in the point diagrams. -/
set_option genInjectivity false
set_option maxHeartbeats 2900000
namespace Concise.NativeIncidenceDiagram.LocalBook.Three
open NativeIncidencePlane (Origin Radial Plus Times Conjugate Opposite Inverse)
open PencilMoves (product_axis zero_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i x y z u v : X}
variable (h : Three Q e f i)
include h

theorem real_conj (hx : FiniteReal Q e f x) : Conjugate Q e f x x := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,c⟩ := p.conjugate_exists r (h.real_axis hx)
  obtain ⟨_,_,a,u,ax⟩ := hx
  have m := (p.conj_times r (h.mark_conj a) c (h.signed_fixed u)).mp ax
  exact cancel_factor (p.full_rays r s) (h.mark_nonzero a) m ax ▸ c

theorem real_add (hx : FiniteReal Q e f x) (hy : FiniteReal Q e f y)
    (g : Plus Q e f x y z) : FiniteReal Q e f z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,_,a,u,ax⟩ := hx
  obtain ⟨_,_,b,v,by'⟩ := hy
  obtain ⟨_,ab⟩ := p.product_exists r s a.axis b.axis
  obtain ⟨_,bu⟩ := p.product_exists r s b.axis (product_axis ax)
  obtain ⟨_,av⟩ := p.product_exists r s a.axis (product_axis by')
  obtain ⟨_,sum⟩ := p.sum_exists ho (product_axis bu) (product_axis av)
  exact ⟨_,_,h.mark_product a b ab,
    h.signed_sum (h.signed_product b.literal u bu) (h.signed_product a.literal v av) sum,
    h.clear_sum ax by' g ab bu av sum⟩

theorem real_mul (hx : FiniteReal Q e f x) (hy : FiniteReal Q e f y)
    (g : Times Q e f x y z) : FiniteReal Q e f z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,_,a,u,ax⟩ := hx
  obtain ⟨_,_,b,v,by'⟩ := hy
  obtain ⟨_,ab⟩ := p.product_exists r s a.axis b.axis
  obtain ⟨_,uv⟩ := p.product_exists r s (product_axis ax) (product_axis by')
  exact ⟨_,_,h.mark_product a b ab,h.signed_product u v uv,h.clear_product ax by' g ab uv⟩

private theorem scaled_opp (op : Opposite Q e f x y) (tx : Times Q e f z x u)
    (ty : Times Q e f z y v) : Opposite Q e f u v := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨o,ho,add⟩ := op
  have rz : Radial Q e z := by obtain ⟨_,_,g,_⟩ := tx; exact g.1
  have zo : Times Q e f z o o := ⟨_,_,p.on_axis rz ho,p.on_axis (.inl rfl) ho,rz⟩
  exact ⟨_,ho,p.left_dist r s h.no_box add tx ty zo⟩

theorem real_neg (hx : FiniteReal Q e f x) (op : Opposite Q e f x y) :
    FiniteReal Q e f y := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,_,a,u,ax⟩ := hx
  have ry : Radial Q e y := by
    obtain ⟨_,ho,k⟩ := op
    exact ((p.vertical ho).mpr k).axes.2.1
  obtain ⟨_,ay⟩ := p.product_exists r s a.axis ry
  exact ⟨_,_,a,h.signed_opp u (h.scaled_opp op ax ay),ay⟩

theorem real_inv (hx : FiniteReal Q e f x) (inv : Inverse Q e f x y) :
    FiniteReal Q e f y := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨a,u,ha,hu,ax⟩ := hx
  have ry : Radial Q e y := by obtain ⟨_,_,_,g,_⟩ := inv; exact g.2.1
  obtain ⟨_,m⟩ := p.product_exists r s (product_axis ax) ry
  have uy : Times Q e f u y a := p.mul_assoc r s h.no_box ax inv m (p.times_one r ha.axis) ▸ m
  rcases h.signed_cases hu with ho|hp|⟨_,hp,op⟩
  · exact False.elim ((p.factors_nonzero r s uy (h.mark_nonzero ha)).1 ho)
  · exact ⟨_,_,hp,ha.literal,uy⟩
  · obtain ⟨_,vy⟩ := p.product_exists r s hp.axis ry
    have opp := h.scaled_opp op (h.drawing_comm uy) (h.drawing_comm vy)
    exact ⟨_,_,hp,h.signed_opp ha.literal opp,vy⟩

theorem real_square (hx : FiniteReal Q e f x) (g : Times Q e f x x z) :
    NonnegRatio Q e f z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,_,a,u,ax⟩ := hx
  obtain ⟨_,aa⟩ := p.product_exists r s a.axis a.axis
  obtain ⟨_,uu⟩ := p.product_exists r s (product_axis ax) (product_axis ax)
  have m := h.clear_product ax ax g aa uu
  have d := h.mark_product a a aa
  rcases h.signed_square u uu with ho|pos
  · have zero : Times Q e f _ _ _ := ⟨_,_,p.on_axis d.axis ho,p.on_axis (.inl rfl) ho,d.axis⟩
    exact .inl (cancel_factor (p.full_rays r s) (h.mark_nonzero d) zero m ▸ ho)
  · exact .inr ⟨_,_,d,pos,m⟩

#print axioms real_conj
#print axioms real_add
#print axioms real_mul
#print axioms scaled_opp
#print axioms real_neg
#print axioms real_inv
#print axioms real_square
end Concise.NativeIncidenceDiagram.LocalBook.Three
