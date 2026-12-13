import NativeFlowExprCode

/-! Two successive mate operations add a point. Repetition and a mate
of a scaled unit give the signed rational coefficients of each code. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Plus Times Inverse Opposite Numeral)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z : X}

namespace Words

def mate (a : Expr) : Expr := .shift .zero a

def add (a b : Expr) : Expr := .shift a (mate b)

def multiple (a : Expr) (n : Nat) : Expr :=
  Nat.rec .zero (fun _ t => add t a) n

def component (q : Expr) (n : Nat) : Int → Expr
  | .ofNat r => multiple (mate (multiple (mate q) n.succ)) r
  | .negSucc r => multiple (mate (multiple q n.succ)) r.succ

variable {a b : Expr} {d w u v : X} {n : Nat} {j : Int}
variable (h : Three Q e f i)
include h

theorem mate_value (ax : a.Value Q e i x) (g : Mate Q e x y) :
    (mate a).Value Q e i y := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  exact ⟨o,x,ho,ax,y,g,(projective_plus h _ _ _).mpr
    (p.commute ho (p.plus_zero g.2.1 ho))⟩

theorem add_value (ax : a.Value Q e i x) (by' : b.Value Q e i y) (s : Plus Q e f x y z) :
    (add a b).Value Q e i z := by
  obtain ⟨_,_,⟨_,_,_,g,v,_,_⟩,_⟩ := (mate b).value h
  have m : Mate Q e y _ := Expr.unique h g by' ▸ v
  exact ⟨x,_,ax,mate_value h by' m,y,m.reverse h,(projective_plus h _ _ _).mpr s⟩

theorem multiple_value (ax : a.Value Q e i x) (num : Numeral Q e f n y) :
    ∃ z, (multiple a n).Value Q e i z ∧ Times Q e f x y z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have rx := Site.radial h (site_iff_expr.mpr ⟨a,ax⟩)
  refine Nat.rec (motive := fun n => ∀ {y}, Numeral Q e f n y →
    ∃ z, (multiple a n).Value Q e i z ∧ Times Q e f x y z)
    (fun {y} hy => ⟨y,hy,CodeDraw.times_zero h rx hy⟩) ?_ n num
  rintro _ ih y ⟨_,g,s⟩
  obtain ⟨_,val,m⟩ := ih g
  obtain ⟨_,prod⟩ := p.product_exists r t rx s.1
  exact ⟨_,add_value h val ax (p.left_dist r t h.no_box s m (p.times_one r rx) prod),prod⟩

theorem opposite (ax : a.Value Q e i x) (nx : NormGraph Q e f x e) :
    ∃ y, (mate a).Value Q e i y ∧ Opposite Q e f x y ∧ Q x y ∧ Radial Q e y := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,cx,norm⟩ := nx
  obtain ⟨y,s⟩ := p.solve ho cx.1 (zero_axis ho)
  have ry := ((p.vertical ho).mpr s).axes.2.1
  obtain ⟨_,prod⟩ := p.product_exists r t cx.2.1 ry
  have sum := p.left_dist r t h.no_box s norm prod (CodeDraw.times_zero h cx.2.1 ho)
  have hit := (h.symmetric x y).mpr ((cx.2.2 _ ry).mpr ⟨_,h.drawing_comm prod,_,ho,sum⟩)
  exact ⟨y,mate_value h ax ⟨cx.1,ry,.inr hit⟩,⟨_,ho,s⟩,hit,ry⟩

theorem scaled (rx : Radial Q e x) (by' : b.Value Q e i y) (edge : Q x y)
    (hd : Numeral Q e f n.succ d) (inv : Inverse Q e f d w) :
    ∃ z, (mate (multiple b n.succ)).Value Q e i z ∧ Times Q e f x w z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,_,_,g,_⟩ := id inv
  have ry := Site.radial h (site_iff_expr.mpr ⟨b,by'⟩)
  obtain ⟨_,v,m⟩ := multiple_value h by' hd
  obtain ⟨_,out⟩ := p.product_exists r t rx g.2.1
  have hit := preserve_edge h rx ry edge ⟨n,hd⟩ inv out m
  exact ⟨_,mate_value h v ⟨product_axis m,product_axis out,
    .inr ((h.symmetric _ _).mp hit)⟩,out⟩

theorem scaled_multiple (ax : a.Value Q e i x) (num : Numeral Q e f n y)
    (mul : Times Q e f u w x) (prod : Times Q e f u y z) :
    ∃ v, (multiple a n).Value Q e i v ∧ Times Q e f z w v := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,_,_,gw,_⟩ := id mul
  obtain ⟨_,v,out⟩ := multiple_value h ax num
  exact ⟨_,v,h.clear_product mul (p.times_one r (numeral_radial num))
    (p.times_one r gw.2.1) prod out⟩

theorem component_value (ax : a.Value Q e i x) (nx : NormGraph Q e f x e)
    (hd : Numeral Q e f n.succ d) (inv : Inverse Q e f d w)
    (tr : IntegerReading Q e f j y) (prod : Times Q e f x y z) :
    ∃ v, (component a n j).Value Q e i v ∧ Times Q e f z w v := by
  obtain ⟨_,v,opp,edge,ry⟩ := opposite h ax nx
  cases j with
  | ofNat k =>
    obtain ⟨_,value,m⟩ := scaled h (norm_input nx) v edge hd inv
    exact scaled_multiple h value (n:=k) tr m prod
  | negSucc k =>
    obtain ⟨_,ht,_,ho,s⟩ := tr
    obtain ⟨_,value,m⟩ := scaled h ry ax ((h.symmetric _ _).mp edge) hd inv
    exact scaled_multiple h value (n:=k.succ) ht m
      (opposite_product h opp ⟨_,ho,h.ground.2.moves.commute ho s⟩ prod)

end Words

def toExpr (c : GaussianCode) : Expr :=
  Words.add (Words.component .unit c.den c.re) (Words.component .imag c.den c.im)

theorem toExpr_common (h : Three Q e f i) (c : GaussianCode) :
    ∃ x, (toExpr c).Value Q e i x ∧ PointEncoded Q e f i c x := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨j,k,n⟩ := c
  obtain ⟨x,hx⟩ := CodeDraw.literal h j
  obtain ⟨y,hy⟩ := CodeDraw.literal h k
  obtain ⟨d,hd⟩ := CodeDraw.number h n.succ
  obtain ⟨w,rw,_,inv,_⟩ := p.right_inverse r t (numeral_radial hd) (h.mark_nonzero ⟨n,hd⟩)
  obtain ⟨_,ci,_,im⟩ := h.imag_unit
  have rx := h.signed_axis ⟨_,hx⟩
  obtain ⟨_,iy⟩ := p.product_exists r t ci.1 (h.signed_axis ⟨_,hy⟩)
  obtain ⟨_,val1,left⟩ := Words.component_value (a:=.unit) h rfl (unit_norm h)
    hd inv hx (p.one_times rx)
  obtain ⟨_,val2,right⟩ := Words.component_value (a:=.imag) h rfl
    ⟨_,ci,h.drawing_comm im⟩ hd inv hy iy
  obtain ⟨_,sum⟩ := p.sum_exists ho rx (product_axis iy)
  obtain ⟨_,val⟩ := p.product_exists r t sum.1 rw
  exact ⟨_,Words.add_value h val1 val2 (p.right_dist r t h.no_box sum left right val),
    CodeDraw.fraction h hx hy hd iy sum inv val⟩

theorem toExpr_iff (h : Three Q e f i) (c : GaussianCode) (x : X) :
    (toExpr c).Value Q e i x ↔ PointEncoded Q e f i c x := by
  obtain ⟨_,v,j⟩ := toExpr_common h c
  exact ⟨fun a => Expr.unique h v a ▸ j,fun a => h.code_unique j a ▸ v⟩

theorem site_drawn (h : Three Q e f i) (x : X) : Site Q e i x ↔ Drawn Q e f i x := by
  refine site_iff_expr.trans (Iff.trans ?_ (drawn_iff_encoded h).symm)
  exact ⟨fun ⟨t,v⟩ => ⟨_,(toCode_iff h t x).mpr v⟩,fun ⟨c,j⟩ => ⟨_,(toExpr_iff h c x).mpr j⟩⟩

theorem expr_roundtrip (h : Three Q e f i) (t : Expr) (x : X) :
    (toExpr (toCode h t)).Value Q e i x ↔ t.Value Q e i x :=
  (toExpr_iff h _ _).trans (toCode_iff h _ _)

theorem code_roundtrip (h : Three Q e f i) (c : GaussianCode) (x : X) :
    PointEncoded Q e f i (toCode h (toExpr c)) x ↔ PointEncoded Q e f i c x :=
  (toCode_iff h _ _).trans (toExpr_iff h _ _)

#print axioms toExpr
#print axioms toExpr_common
#print axioms toExpr_iff
#print axioms site_drawn
#print axioms expr_roundtrip
#print axioms code_roundtrip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
