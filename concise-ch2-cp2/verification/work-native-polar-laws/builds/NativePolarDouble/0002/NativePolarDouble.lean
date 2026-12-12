import NativePolarRight

/-! A central imaginary mark and central fixed readings suffice.
The sum of x and its reflection is fixed. Their difference becomes
fixed on multiplication by the imaginary mark. This recovers the
double of x, where only cancellation of the doubled unit is needed. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
namespace Concise.NativeIncidenceDiagram.PencilMoves
open NativeIncidencePlane (Origin Radial Plus Times Opposite Conjugate)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c t : X}
variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
variable (hb : ¬ Box Q)
include p r pr hb

private theorem commute_divide (prod : Times Q e f a x t) (na : ¬ Origin Q a)
    (left : ∀ {v}, Times Q e f a y v → Times Q e f y a v)
    (top : ∀ {v}, Times Q e f t y v → Times Q e f y t v)
    (xy : Times Q e f x y z) : Times Q e f y x z := by
  have ra : Radial Q e a := by obtain ⟨_,_,g,_⟩ := prod; exact g.1
  have rx : Radial Q e x := by obtain ⟨_,_,g,_⟩ := xy; exact g.1
  have ry : Radial Q e y := by obtain ⟨_,_,_,g,_⟩ := xy; exact g.2.1
  obtain ⟨_,ay⟩ := p.product_exists r pr ra ry
  obtain ⟨_,ty⟩ := p.product_exists r pr (product_axis prod) ry
  obtain ⟨_,az⟩ := p.product_exists r pr ra (product_axis xy)
  obtain ⟨_,vx⟩ := p.product_exists r pr (product_axis ay) rx
  obtain ⟨_,yx⟩ := p.product_exists r pr ry rx
  obtain ⟨_,aw⟩ := p.product_exists r pr ra (product_axis yx)
  have t1 := p.mul_assoc r pr hb prod xy ty az
  have t2 := p.mul_assoc r pr hb (left ay) prod vx (top ty)
  have t3 := p.mul_assoc r pr hb ay yx vx aw
  have eq := (t3.symm.trans t2).trans t1
  exact cancel_factor (p.full_rays r pr) na (eq ▸ aw) az ▸ yx

private theorem fixed_skew (ca : Conjugate Q e f x a) (diff : Plus Q e f a b x)
    (prod : Times Q e f i b t) : Conjugate Q e f t t := by
  have ri := drawn_axis r ⟨.imag,(rfl : i=i)⟩
  have re := r.origin
  obtain ⟨o,ho⟩ := re
  have copy := r
  obtain ⟨g,ge,_,⟨w,hw,neg⟩,test⟩ := copy
  obtain rfl := p.zero_unique ho hw
  have ci := (Reflection.graph p.grid r.origin p.make g ge test i _).mpr ⟨ri,rfl⟩
  have rb := ((p.vertical ho).mpr diff).axes.2.1
  obtain ⟨v,cb⟩ := p.conjugate_exists r rb
  obtain ⟨u,ct⟩ := p.conjugate_exists r (product_axis prod)
  have diff' := (p.conj_plus r (p.conj_involutive r pr hb ca) cb ca).mp diff
  obtain ⟨_,sum⟩ := p.sum_exists ho rb cb.2.1
  obtain ⟨_,big⟩ := p.sum_exists ho ca.2.1 sum.1
  have zero := p.cancel ho ((p.add_assoc r pr hb diff sum diff' big).symm ▸ big)
    (p.plus_zero ca.2.1 ho)
  obtain ⟨_,mb⟩ := p.product_exists r pr ci.2.1 rb
  have mv := (p.conj_times r ci cb ct).mp prod
  obtain ⟨j,hj⟩ := p.make e b (.inl rfl) rb
  have ob : Times Q e f o b o := ⟨o,j,p.on_axis (zero_axis ho) ho,hj,zero_axis ho⟩
  have io : Times Q e f (g.send i) o o :=
    ⟨_,_,p.on_axis ci.2.1 ho,p.on_axis (.inl rfl) ho,ci.2.1⟩
  have eq := p.cancel ho (p.left_dist r pr hb (zero ▸ sum) mb mv io)
    (p.commute ho (p.right_dist r pr hb neg prod mb ob))
  exact eq ▸ ct

theorem double_commute
    (ic : ∀ {x z}, Times Q e f i x z → Times Q e f x i z)
    (rc : ∀ {x y z}, Conjugate Q e f x x → Times Q e f x y z → Times Q e f y x z)
    (it : ¬ Origin Q i) (two : ∀ {t}, Plus Q e f e e t → ¬ Origin Q t)
    (h : Times Q e f x y z) : Times Q e f y x z := by
  obtain ⟨_,ho⟩ := r.origin
  have rx : Radial Q e x := by obtain ⟨_,_,g,_⟩ := h; exact g.1
  have ry : Radial Q e y := by obtain ⟨_,_,_,g,_⟩ := h; exact g.2.1
  obtain ⟨a,ca⟩ := p.conjugate_exists r rx
  obtain ⟨b,diff⟩ := p.solve ho ca.2.1 rx
  have rb := ((p.vertical ho).mpr diff).axes.2.1
  obtain ⟨s,sum⟩ := p.sum_exists ho rx ca.2.1
  obtain ⟨_,cs⟩ := p.conjugate_exists r sum.1
  have fix : Conjugate Q e f s s := p.single ho
    ((p.conj_plus r ca (p.conj_involutive r pr hb ca) cs).mp sum) (p.commute ho sum) ▸ cs
  obtain ⟨_,ib⟩ := p.product_exists r pr (drawn_axis r ⟨.imag,(rfl : i=i)⟩) rb
  obtain ⟨_,by'⟩ := p.product_exists r pr rb ry
  obtain ⟨_,sy⟩ := p.product_exists r pr sum.1 ry
  have yb := p.commute_divide r pr hb ib it ic (rc (p.fixed_skew r pr hb ca diff ib)) by'
  obtain ⟨d,sd⟩ := p.sum_exists ho (.inl rfl) (.inl rfl)
  obtain ⟨_,dx⟩ := p.product_exists r pr sd.1 rx
  obtain ⟨_,add⟩ := p.sum_exists ho sum.1 rb
  have xx := p.right_dist r pr hb sd (p.one_times rx) (p.one_times rx) dx
  have sb := p.add_assoc r pr hb sum diff add xx ▸ add
  apply p.commute_divide r pr hb dx (two sd) _ _ h
  · intro v dv
    obtain ⟨_,yd⟩ := p.product_exists r pr ry sd.1
    exact p.single ho (p.left_dist r pr hb sd (p.times_one r ry) (p.times_one r ry) yd)
      (p.right_dist r pr hb sd (p.one_times ry) (p.one_times ry) dv) ▸ yd
  · intro v tv
    obtain ⟨_,yt⟩ := p.product_exists r pr ry (product_axis dx)
    exact p.single ho (p.left_dist r pr hb sb (rc fix sy) yb yt)
      (p.right_dist r pr hb sb sy by' tv) ▸ yt

#print axioms commute_divide
#print axioms fixed_skew
#print axioms double_commute
end Concise.NativeIncidenceDiagram.PencilMoves
