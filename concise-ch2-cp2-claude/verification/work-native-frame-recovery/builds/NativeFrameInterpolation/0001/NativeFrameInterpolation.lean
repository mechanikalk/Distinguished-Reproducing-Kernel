import NativeFrameInterpolationCore

/-! Three scalar readings separate points. Apply the complementary
cube argument at the marks 2 and 3. Distinct inputs would give
2(1-x)+2(1-y)=4 from the first test and =3 from the second. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Plus Times Opposite Power)
open PencilMoves (product_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c d u v w k s t j : X}

def CubicProbe (Q : X → X → Prop) (e f x z : X) :=
  ∃ u, Plus Q e f e x u ∧ Power Q e f u 3 z

namespace Cubic

theorem double (h : Three Q e f i) (two : Plus Q e f e e k) (xx : Plus Q e f x x u) :
    Times Q e f k x u := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have rx := ((p.vertical ho).mpr xx).axes.1
  obtain ⟨_,prod⟩ := p.product_exists r pr two.1 rx
  exact p.single ho (p.right_dist r pr h.no_box two (p.one_times rx) (p.one_times rx) prod) xx ▸ prod

theorem scaled (h : Three Q e f i) (kx : Times Q e f k x u) (px : Power Q e f x 3 z)
    (kk : Times Q e f k k a) (k3 : Times Q e f a k b) :
    ∃ w, Times Q e f b z w ∧ Power Q e f u 3 w := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  have ru := product_axis kx
  obtain ⟨_,uu⟩ := p.product_exists r pr ru ru
  obtain ⟨_,u3⟩ := p.product_exists r pr (product_axis uu) ru
  obtain ⟨_,xx,x3⟩ := steps h px
  have square := h.clear_product kx kx xx kk uu
  exact ⟨_,h.clear_product square kx x3 k3 u3,_,⟨u,⟨e,⟨ru,rfl⟩,p.one_times ru⟩,uu⟩,u3⟩

theorem prepare (h : Three Q e f i) (two : Plus Q e f e e k) (three : Plus Q e f k e j)
    (ox : Opposite Q e f x a) (dx : Plus Q e f x x c)
    (plus : Plus Q e f e x u) (minus : Plus Q e f e a v) (twice : Plus Q e f e c w)
    (vv : Plus Q e f v v s) : Plus Q e f v u k ∧ Plus Q e f s w j := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho,neg⟩ := ox
  have xe := p.regroup r pr h.no_box neg (p.commute ho minus)
    (p.commute ho (p.plus_zero h.positive_unit.axis ho))
  have vx := p.commute ho xe
  have su := crossed h vx vx vv dx two
  exact ⟨p.commute ho (p.regroup r pr h.no_box plus xe two),
    p.regroup r pr h.no_box su (p.commute ho twice) three⟩

end Cubic

theorem cubic_interpolation (h : Three Q e f i)
    (ox : Opposite Q e f x a) (oy : Opposite Q e f y b)
    (dx : Plus Q e f x x c) (dy : Plus Q e f y y d)
    (x1 : CubicProbe Q e f x z) (y1 : CubicProbe Q e f y z)
    (xn : CubicProbe Q e f a w) (yn : CubicProbe Q e f b w)
    (x2 : CubicProbe Q e f c u) (y2 : CubicProbe Q e f d u) : x=y := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have rx := ((p.vertical ho).mpr dx).axes.1
  have ry := ((p.vertical ho).mpr dy).axes.1
  rcases p.axis_split r rx ry with eq|ne
  · exact eq
  obtain ⟨_,ex,px⟩ := x1
  obtain ⟨_,ey,py⟩ := y1
  obtain ⟨m,mx,pm⟩ := xn
  obtain ⟨n,ny,pn⟩ := yn
  obtain ⟨_,tx,pt⟩ := x2
  obtain ⟨_,ty,pv⟩ := y2
  have er := h.positive_unit.axis
  obtain ⟨_,two⟩ := p.sum_exists ho er er
  obtain ⟨_,three⟩ := p.sum_exists ho two.1 er
  obtain ⟨_,four⟩ := p.sum_exists ho two.1 two.1
  have mk2 := h.mark_sum h.positive_unit h.positive_unit two
  have mk3 := mk2.step three
  obtain ⟨M,mm⟩ := p.sum_exists ho mx.1 mx.1
  obtain ⟨N,nn⟩ := p.sum_exists ho ny.1 ny.1
  obtain ⟨ac,mt⟩ := Cubic.prepare h two three ox dx ex mx tx mm
  obtain ⟨bd,nv⟩ := Cubic.prepare h two three oy dy ey ny ty nn
  have mn : m≠n := by
    intro eq
    obtain rfl := p.cancel ho (eq ▸ ac) bd
    exact ne (p.cancel ho ex ey)
  have mn2 := Cubic.complement h ac bd mk2 mn pm pn px py
  have mn4 := Cubic.crossed h mn2 mn2 mm nn four
  have km := Cubic.double h two mm
  have kn := Cubic.double h two nn
  have neq : M≠N := fun eq => mn (cancel_factor (p.full_rays r pr) (h.mark_nonzero mk2) (eq ▸ km) kn)
  obtain ⟨_,kk⟩ := p.product_exists r pr two.1 two.1
  obtain ⟨_,k3⟩ := p.product_exists r pr (product_axis kk) two.1
  obtain ⟨_,mulM,pM⟩ := Cubic.scaled h km pm kk k3
  obtain ⟨_,mulN,pN⟩ := Cubic.scaled h kn pn kk k3
  obtain rfl := (p.full_rays r pr).single mulM mulN
  have mn3 := Cubic.complement h mt nv mk3 neq pM pN pt pv
  have eq := p.single ho mn3 mn4
  have bad := p.cancel ho (eq ▸ three) four
  have zero := p.cancel ho (bad.symm ▸ two) (p.plus_zero er ho)
  exact False.elim (p.unit_from_reflection r (zero.symm ▸ ho))

#print axioms CubicProbe
#print axioms Cubic.double
#print axioms Cubic.scaled
#print axioms Cubic.prepare
#print axioms cubic_interpolation
end Concise.NativeIncidenceDiagram.LocalBook.Profile
