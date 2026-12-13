import NativeTableResponseBase

/-! The two axial inputs give ordered factors h = 1 + xk and t = 1 + kx. Their reference response is (ht)h without any commutation law. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {h i l' t' : X}
variable (p : Spine Q e f o)
include p

theorem line_pair (rx : Radial Q e x) (adj : Adjoint Q e f y k) (xk : Times Q e f x k a) :
    Projective.pairing Q e x y a :=
  pair_grid p (p.row_zero rx) (p.row_zero adj.radial) adj (adjoint_zero p) xk
    (p.times_zero_right (zero_axis p.origin))
    ((Seed.moves p.incidence p.moves).plus_zero (product_axis xk) p.origin)

theorem line_tangent (g : Projective.pairing Q e x y i) (ei : Plus Q e f e i h)
    (gx : Grid Q e f a b x) (gu : Grid Q e f c d u)
    (q : Projective.pairing Q e u y k) (ka : Times Q e f k a l) (kb : Times Q e f k b t)
    (cl : Plus Q e f c l r) (dt : Plus Q e f d t s)
    (hr : Times Q e f h r l') (hs : Times Q e f h s t') :
    Tangent Q e x y u v ↔ Grid Q e f l' t' v := by
  have m := Seed.moves p.incidence p.moves
  have sc := p.incidence.projective_scale p.moves
  constructor
  · rintro ⟨_,q',w,sw,j,⟨_,h',sum⟩,_,⟨_,g',step⟩,sj⟩
    obtain rfl := pair_unique p q' q
    obtain rfl := pair_unique p g' g
    obtain rfl := m.single p.origin ((p.incidence.projective_plus p.moves _ _ _).mp step) ei
    obtain ⟨_,_,_,_,_,gx',kl,kt,gw⟩ := (sc _ _ _).mp sw
    obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx' gx (fun _ => Iff.rfl)
    obtain rfl := p.incidence.rays.single kl ka
    obtain rfl := p.incidence.rays.single kt kb
    obtain ⟨_,_,_,_,_,gj,xm,ym,gv⟩ := (sc _ _ _).mp sj
    obtain ⟨cx,dy⟩ := p.incidence.sum_coords p.moves h' gu gw gj sum
    obtain rfl := m.single p.origin cx cl
    obtain rfl := m.single p.origin dy dt
    exact p.incidence.rays.single xm hr ▸ p.incidence.rays.single ym hs ▸ gv
  · intro gv
    obtain ⟨w,gw⟩ := p.incidence.make p.moves (product_axis ka) (product_axis kb)
    obtain ⟨j,gj⟩ := p.incidence.make p.moves cl.1 dt.1
    have add : AddPoint Q e f u w j := ⟨_,_,_,_,_,_,gu,gw,cl,dt,gj⟩
    have form : Projective.form Q e true x y h :=
      ⟨i,g,(p.incidence.projective_plus p.moves _ _ _).mpr ei⟩
    exact ⟨k,q,w,(sc _ _ _).mpr ⟨q.1,_,_,_,_,gx,ka,kb,gw⟩,
      j,(p.incidence.intrinsic_sum p.moves _ _ _).mp add,
      h,form,(sc _ _ _).mpr ⟨ei.1,_,_,_,_,gj,hr,hs,gv⟩⟩

theorem line_response (rx : Radial Q e x) (ry : Radial Q e y) (adj : Adjoint Q e f y k)
    (xk : Times Q e f x k a) (kx : Times Q e f k x b) (ea : Plus Q e f e a h)
    (eb : Plus Q e f e b t) (ht : Times Q e f h t u) (uh : Times Q e f u h w) :
    Response Q e f x y e f z ↔ z=w := by
  have m := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  have ro : Radial Q e o := zero_axis p.origin
  have oo := m.plus_zero ro p.origin
  have eo := m.plus_zero re p.origin
  have ge := p.row_zero re
  have gf := p.incidence.mark p.origin
  have gx := p.row_zero rx
  have g := line_pair p rx adj xk
  have pe := line_pair p re adj (p.unit_left adj.1)
  have pf := pair_grid p gf (p.row_zero ry) adj (adjoint_zero p)
    (p.times_zero_left adj.1) (p.times_zero_right re) oo
  have left (v : X) : Tangent Q e x y e v ↔ Grid Q e f u o v :=
    line_tangent p g ea gx ge pe kx (p.times_zero_right adj.1) eb oo ht (p.times_zero_right ea.1)
  have right (v : X) : Tangent Q e x y f v ↔ Grid Q e f o h v :=
    line_tangent p g ea gx gf pf (p.times_zero_left rx) (p.times_zero_right ro)
      oo eo (p.times_zero_right ea.1) (p.unit_right ea.1)
  have diff := m.commute p.origin (m.plus_zero (product_axis uh) p.origin)
  have area {j l b} (gj : Grid Q e f u o j) (gl : Grid Q e f o h l) :=
    area_by_columns p gj gl uh (p.times_zero_right ro) b
  constructor
  · intro out
    have gu := p.row_zero (product_axis ht)
    obtain ⟨b,gb⟩ := p.incidence.make p.moves ro ea.1
    exact out u b w ((left u).mpr gu) ((right b).mpr gb) ((area gu gb).mpr diff)
  · intro eq j l c hu hv ar
    exact eq.trans (m.cancel p.origin diff ((area ((left j).mp hu) ((right l).mp hv)).mp ar))

#print axioms line_pair
#print axioms line_tangent
#print axioms line_response
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction
