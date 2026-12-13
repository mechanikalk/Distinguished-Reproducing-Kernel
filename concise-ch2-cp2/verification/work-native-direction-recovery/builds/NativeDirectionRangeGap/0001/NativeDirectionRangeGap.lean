import NativeBasisDual

/-! The compact denominator splits into the norm of the signed
pairing and a sum of two represented terms. For an axial first
point x and coordinates (b,c) of the other point the terms are
the norm of x−b and the product of 1+N(x) with N(c). -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Conjugate Pairing)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i a b c x y z u v w d r t s l m : X}

theorem norm_prod (h : ReciprocalPanel Q e f i) (na : Represented Q e f a)
    (nb : Represented Q e f b) (m : Times Q e f a b c) : Represented Q e f c := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨x,nx⟩ := na
  obtain ⟨y,ny⟩ := nb
  obtain ⟨z,mz⟩ := p.product_exists r pr (norm_input nx) (norm_input ny)
  obtain ⟨_,nz⟩ := Basis.norm_axis h (product_axis mz)
  exact ⟨z,(p.full_rays r pr).single (Basis.norm_product h nx ny nz mz) m ▸ nz⟩

theorem unit_step (h : ReciprocalPanel Q e f i) (sums : NormSum Q e f) : NormStep Q e f :=
  fun _ _ na => sums _ _ _ ⟨e,e,h.moves.conj_unit h.reflection,h.moves.one_times (.inl rfl)⟩ na

#print axioms norm_prod
#print axioms unit_step

namespace Gap
variable (h : ReciprocalPanel Q e f i)
include h

theorem ungroup (ab : Plus Q e f a b u) (bc : Plus Q e f b c v) (av : Plus Q e f a v w) :
    Plus Q e f u c w := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,ho⟩ := r.origin
  exact p.commute ho (p.regroup r pr h.no_box (p.commute ho bc)
    (p.commute ho ab) (p.commute ho av))

theorem swap (ab : Plus Q e f a b u) (ac : Plus Q e f a c v) (uc : Plus Q e f u c w) :
    Plus Q e f v b w := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,ho⟩ := r.origin
  exact p.commute ho (p.regroup r pr h.no_box (p.commute ho ab) ac uc)

/-- Expand (1+x)(1+y), leaving the product xy as the last summand. -/
theorem expand (ex : Plus Q e f e x u) (ey : Plus Q e f e y v)
    (sum : Plus Q e f x y s) (prod : Times Q e f x y t) (uv : Times Q e f u v d)
    (es : Plus Q e f e s w) : Plus Q e f w t d := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,ho⟩ := r.origin
  have ry := ((p.vertical ho).mpr ey).axes.2.1
  obtain ⟨_,uy⟩ := p.product_exists r pr ex.1 ry
  have yt := p.right_dist r pr h.no_box ex (p.one_times ry) prod uy
  have all := p.left_dist r pr h.no_box ey (p.times_one r ex.1) uy uv
  exact ungroup h (ungroup h ex sum es) yt all

/-- The difference of the two sums of products is N(x−b). -/
theorem cross_sum {Xc Bc : X} (cx : Conjugate Q e f x Xc) (cb : Conjugate Q e f b Bc)
    (xx : Times Q e f x Xc u) (bb : Times Q e f b Bc v)
    (xb : Times Q e f x Bc l) (bx : Times Q e f b Xc m)
    (diag : Plus Q e f u v d) (both : Plus Q e f l m s) :
    ∃ z, Represented Q e f z ∧ Plus Q e f s z d := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨c,add⟩ := p.solve ho cb.1 cx.1
  have rc := ((p.vertical ho).mpr add).axes.2.1
  obtain ⟨C,cc⟩ := p.conjugate_exists r rc
  have star := (p.conj_plus r cb cc cx).mp add
  obtain ⟨z,cc'⟩ := p.product_exists r pr rc cc.2.1
  obtain ⟨_,xc⟩ := p.product_exists r pr cx.1 cc.2.1
  obtain ⟨_,bc⟩ := p.product_exists r pr cb.1 cc.2.1
  have uu := p.left_dist r pr h.no_box star xb xc xx
  have cut := p.right_dist r pr h.no_box add bc cc' xc
  have mm := p.left_dist r pr h.no_box star bb bc bx
  obtain ⟨_,part⟩ := p.sum_exists ho (product_axis xb) (product_axis bc)
  have ug := ungroup h part cut uu
  have sg := ungroup h part (p.commute ho mm) both
  exact ⟨z,⟨c,C,cc,h.drawing_comm cc'⟩,swap h ug sg diag⟩

theorem scalar {Xc Bc : X} (cx : Conjugate Q e f x Xc) (cb : Conjugate Q e f b Bc)
    (xx : Times Q e f x Xc v) (bb : Times Q e f b Bc w)
    (xb : Times Q e f x Bc l) (ex : Plus Q e f e v r) (eb : Plus Q e f e w t)
    (rt : Times Q e f r t d) (sum : Plus Q e f e l u) (n : NormGraph Q e f u a) :
    ∃ z, Represented Q e f z ∧ Plus Q e f a z d := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,cu,uu⟩ := n
  obtain ⟨_,cl⟩ := p.conjugate_exists r (product_axis xb)
  have bx := h.drawing_comm ((p.conj_times r cx (p.conj_involutive r pr h.no_box cb) cl).mp xb)
  have sum' := (p.conj_plus r (p.conj_unit r) cl cu).mp sum
  obtain ⟨_,eta⟩ := p.product_exists r pr cl.1 cl.2.1
  have vw := Basis.norm_product h ⟨_,cx,h.drawing_comm xx⟩
    ⟨_,p.conj_involutive r pr h.no_box cb,bb⟩ ⟨_,cl,h.drawing_comm eta⟩ xb
  obtain ⟨_,diag⟩ := p.sum_exists ho (product_axis xx) (product_axis bb)
  obtain ⟨_,both⟩ := p.sum_exists ho cl.1 cl.2.1
  obtain ⟨z,nz,add⟩ := cross_sum h cx cb xx bb xb bx diag both
  obtain ⟨_,left⟩ := p.sum_exists ho (.inl rfl) both.1
  obtain ⟨_,right⟩ := p.sum_exists ho (.inl rfl) diag.1
  have out := expand h sum sum' both eta (h.drawing_comm uu) left
  have den := expand h ex eb diag vw rt right
  exact ⟨z,nz,swap h (ungroup h left add right) out den⟩

#print axioms ungroup
#print axioms swap
#print axioms expand
#print axioms cross_sum
#print axioms scalar
end Gap

theorem axis_gap (h : ReciprocalPanel Q e f i) (sums : NormSum Q e f) (rx : Radial Q e x)
    (den : Denominator Q e f true x y d) (xy : SignedForm Q e f true x y u)
    (n : NormGraph Q e f u a) : ∃ z, Represented Q e f z ∧ Plus Q e f a z d := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨j,⟨_,px,ex⟩,k,⟨_,py,ey⟩,prod⟩ := den
  obtain ⟨_,pair,sum⟩ := xy
  obtain ⟨b,c,gy⟩ := p.grid.cover y
  obtain ⟨B,cb⟩ := p.conjugate_exists r gy.1
  obtain ⟨C,cc⟩ := p.conjugate_exists r gy.2.1
  obtain ⟨Xc,cx⟩ := p.conjugate_exists r rx
  obtain ⟨w,xx⟩ := p.product_exists r pr rx cx.2.1
  obtain ⟨v,bb⟩ := p.product_exists r pr gy.1 cb.2.1
  obtain ⟨l,bc⟩ := p.product_exists r pr gy.2.1 cc.2.1
  obtain ⟨m,xb⟩ := p.product_exists r pr rx cb.2.1
  obtain ⟨s,both⟩ := p.sum_exists ho (product_axis bb) (product_axis bc)
  have nx : NormGraph Q e f x w := ⟨_,cx,h.drawing_comm xx⟩
  have nb : NormGraph Q e f b v := ⟨_,cb,h.drawing_comm bb⟩
  have nc : NormGraph Q e f c l := ⟨_,cc,h.drawing_comm bc⟩
  have gx := p.on_axis rx ho
  have mx := Basis.radial_pair h ho nx
  have my := Basis.grid_pair h gy nb nc both
  have mixed : Pairing Q e f x y m :=
    ⟨_,_,_,_,_,_,_,_,gx,gy,cb,cc,xb,h.drawing_comm (h.mul_zero cc.2.1 ho),
      p.plus_zero (product_axis xb) ho⟩
  obtain rfl := p.pairing_unique r pr px mx
  obtain rfl := p.pairing_unique r pr py my
  obtain rfl := p.pairing_unique r pr pair mixed
  change Plus Q e f e _ j at ex
  change Plus Q e f e _ k at ey
  obtain ⟨t,eb⟩ := p.sum_exists ho (.inl rfl) (product_axis bb)
  obtain ⟨q,jt⟩ := p.product_exists r pr ex.1 eb.1
  obtain ⟨g,jc⟩ := p.product_exists r pr ex.1 (product_axis bc)
  have rest := p.left_dist r pr h.no_box (Gap.ungroup h eb both ey) jt jc prod
  obtain ⟨z,nz,cut⟩ := Gap.scalar h cx cb xx bb xb ex eb jt sum n
  have nj := unit_step h sums _ _ ⟨x,nx⟩ ex
  have ng := norm_prod h nj ⟨c,nc⟩ jc
  obtain ⟨_,endSum⟩ := p.sum_exists ho ((p.vertical ho).mpr cut).axes.2.1 (product_axis jc)
  exact ⟨_,sums _ _ _ nz ng endSum,p.regroup r pr h.no_box cut endSum rest⟩

#print axioms axis_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
