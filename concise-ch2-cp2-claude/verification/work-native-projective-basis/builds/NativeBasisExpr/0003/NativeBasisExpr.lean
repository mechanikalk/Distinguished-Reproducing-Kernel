import NativeBasisExprBase

/-! A mate of a repeated ray value clears the denominator by incidence.
Repetition then supplies each signed component, so the expression and
the coordinate reading coincide without a simultaneous evaluator. -/
set_option genInjectivity false
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open Seed
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite Numeral)
open PencilMoves (zero_axis product_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i x y z w : X}
variable (h : Basic Q e f i)
include h

open Flow.Words (add multiple component)
variable {a b : Expr} {d u v : X} {n : Nat} {j : Int}

namespace Words

theorem mate_value (ax : a.Value Q e i x) (g : Mate Q e x y) :
    (Flow.Words.mate a).Value Q e i y := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  exact ⟨o,x,ho,ax,y,g,(h.panel.plus_iff _ _ _).mpr
    (p.commute ho (p.plus_zero g.2.1 ho))⟩

theorem add_value (ax : a.Value Q e i x) (by' : b.Value Q e i y) (s : Plus Q e f x y z) :
    (add a b).Value Q e i z := by
  obtain ⟨_,_,⟨_,_,_,g,_,v,_⟩,_⟩ := expr_value h (Flow.Words.mate b)
  have m : Mate Q e y _ := expr_unique h g by' ▸ v
  exact ⟨x,_,ax,mate_value h by' m,y,mate_reverse h m,(h.panel.plus_iff _ _ _).mpr s⟩

theorem multiple_value (ax : a.Value Q e i x) (num : Numeral Q e f n y) :
    ∃ z, (multiple a n).Value Q e i z ∧ Times Q e f x y z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  have rx := expr_radial h ax
  refine Nat.rec (motive := fun n => ∀ {y}, Numeral Q e f n y →
    ∃ z, (multiple a n).Value Q e i z ∧ Times Q e f x y z)
    (fun {y} hy => ⟨y,hy,h.times_zero rx hy⟩) ?_ n num
  rintro _ ih y ⟨_,g,s⟩
  obtain ⟨_,val,m⟩ := ih g
  obtain ⟨_,prod⟩ := p.product_exists r t rx s.1
  exact ⟨_,add_value h val ax (p.left_dist r t h.no_box s m (p.times_one r rx) prod),prod⟩

theorem opposite (ax : a.Value Q e i x) (nx : NormGraph Q e f x e) :
    ∃ y, (Flow.Words.mate a).Value Q e i y ∧ Opposite Q e f x y ∧ Q x y ∧ Radial Q e y := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,cx,norm⟩ := nx
  obtain ⟨y,s⟩ := p.solve ho cx.1 (zero_axis ho)
  have ry := ((p.vertical ho).mpr s).axes.2.1
  obtain ⟨_,prod⟩ := p.product_exists r t cx.2.1 ry
  have sum := p.left_dist r t h.no_box s norm prod (h.times_zero cx.2.1 ho)
  have hit := (h.symmetric x y).mpr ((cx.2.2 _ ry).mpr ⟨_,h.drawing_comm prod,_,ho,sum⟩)
  exact ⟨y,mate_value h ax ⟨cx.1,ry,.inr hit⟩,⟨_,ho,s⟩,hit,ry⟩

private theorem opposite_product (ox : Opposite Q e f x u) (oy : Opposite Q e f y v)
    (prod : Times Q e f x y z) : Times Q e f u v z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨o,ho,add⟩ := ox
  obtain ⟨_,hj,other⟩ := oy
  have ax := ((p.vertical ho).mpr add).axes
  have ay := ((p.vertical hj).mpr other).axes
  obtain ⟨_,xv⟩ := p.product_exists r t ax.1 ay.2.1
  obtain ⟨_,uv⟩ := p.product_exists r t ax.2.1 ay.2.1
  have left := p.left_dist r t h.no_box (p.zero_unique hj ho ▸ other) prod xv (h.times_zero ax.1 ho)
  have right := p.left_dist r t h.no_box add (h.drawing_comm xv)
    (h.drawing_comm uv) (h.times_zero ay.2.1 ho)
  exact p.cancel ho right (p.commute ho left) ▸ uv

theorem scaled (rx : Radial Q e x) (by' : b.Value Q e i y) (edge : Q x y)
    (hd : Numeral Q e f n.succ d) :
    ∃ z, (Flow.Words.mate (multiple b n.succ)).Value Q e i z ∧ Times Q e f d z x := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,v,m⟩ := multiple_value h by' hd
  obtain ⟨z,rz,dz,_⟩ := p.divide t (numeral_radial hd) (h.mark_nonzero ⟨n,hd⟩) rx
  obtain ⟨_,cy⟩ := p.conjugate_exists r (expr_radial h by')
  obtain ⟨_,cm⟩ := p.conjugate_exists r (product_axis m)
  have cd := h.panel.mark_fixed ((h.panel.axis_marks _).mpr (Axis.Mark.of_numeral hd))
  have both := (p.conj_times r cy cd cm).mp m
  obtain ⟨_,prod,neg⟩ := (cy.2.2 x rx).mp edge
  obtain ⟨_,test⟩ := p.product_exists r t rz cm.2.1
  have eq := p.mul_assoc r t h.no_box (h.drawing_comm dz) (h.drawing_comm both) prod test
  have hit := (cm.2.2 z rz).mpr ⟨_,test,eq ▸ neg⟩
  exact ⟨z,mate_value h v ⟨product_axis m,rz,.inr ((h.symmetric _ _).mp hit)⟩,dz⟩

private theorem scaled_multiple (ax : a.Value Q e i x) (num : Numeral Q e f n y)
    (mul : Times Q e f d x u) (prod : Times Q e f u y z) :
    ∃ v, (multiple a n).Value Q e i v ∧ Times Q e f d v z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,_,g,_⟩ := id mul
  obtain ⟨_,v,out⟩ := multiple_value h ax num
  obtain ⟨_,w⟩ := p.product_exists r t g.1 (product_axis out)
  exact ⟨_,v,(p.mul_assoc r t h.no_box mul out prod w).symm ▸ w⟩

theorem component_value (ax : a.Value Q e i x) (nx : NormGraph Q e f x e)
    (hd : Numeral Q e f n.succ d) (tr : IntegerReading Q e f j y) (prod : Times Q e f x y z) :
    ∃ v, (component a n j).Value Q e i v ∧ Times Q e f d v z := by
  obtain ⟨_,v,opp,edge,ry⟩ := opposite h ax nx
  cases j with
  | ofNat k =>
    obtain ⟨_,value,m⟩ := scaled h (expr_radial h ax) v edge hd
    exact scaled_multiple h value (n:=k) tr m prod
  | negSucc k =>
    obtain ⟨_,ht,_,ho,s⟩ := tr
    obtain ⟨_,value,m⟩ := scaled h ry ax ((h.symmetric _ _).mp edge) hd
    exact scaled_multiple h value (n:=k.succ) ht m
      (opposite_product h opp ⟨_,ho,h.panel.moves.commute ho s⟩ prod)

end Words

theorem expr_of_view (c : GaussianCode) (x : X) :
    (Flow.toExpr c).Value Q e i x ↔ CodeView Q e f i c x := by
  have value {y : X} (g : CodeView Q e f i c y) : (Flow.toExpr c).Value Q e i y := by
    obtain ⟨_,p,r,t,_⟩ := h.ground
    obtain ⟨_,ho⟩ := r.origin
    obtain ⟨_,_,_,_,_,ha,hb,hd,ib,sum,prod⟩ := g
    obtain ⟨_,ci,_,ij⟩ := h.imag_unit
    have unit : NormGraph Q e f e e := ⟨e,p.conj_unit r,p.one_times (.inl rfl)⟩
    obtain ⟨_,av,da⟩ := Words.component_value (a:=.unit) h rfl unit hd ha
      (p.one_times (h.signed_axis ⟨_,ha⟩))
    obtain ⟨_,bv,db⟩ := Words.component_value (a:=.imag) h rfl
      ⟨_,ci,h.drawing_comm ij⟩ hd hb ib
    obtain ⟨_,add⟩ := p.sum_exists ho (expr_radial h av) (expr_radial h bv)
    obtain ⟨_,dtotal⟩ := p.product_exists r t (numeral_radial hd) add.1
    have eq := p.single ho (p.left_dist r t h.no_box add da db dtotal) sum
    have same := cancel_factor (p.full_rays r t) (h.mark_nonzero ⟨_,hd⟩) (eq ▸ dtotal) prod
    exact same ▸ Words.add_value h av bv add
  refine ⟨fun g => ?_,value⟩
  obtain ⟨y,v⟩ := draw h c
  exact expr_unique h (value v) g ▸ v

#print axioms Words.scaled
#print axioms Words.component_value
#print axioms expr_of_view
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
