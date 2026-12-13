import NativeUnitInterior
import NativeUnitOrder
import NativeUnitExterior

/-! The opposite cross product exceeds the diagonal product by two represented
squares. The first point alone has to be interior. Equality detects equal rows. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis cancel_factor)

variable {X : Type} {Q : X → X → Prop}
variable {e f o x y w u v b d h k r s t z j l n m : X}

theorem hyperbolic_remainder (p : Spine Q e f o)
    (left : Plus Q e f n u e) (right : Plus Q e f m b e)
    (step : Plus Q e f n r m) : Plus Q e f b r u := by
  have ops := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  obtain ⟨_,sum⟩ := ops.sum_exists p.origin ((add _ _ _).mpr step).2.1
    ((add _ _ _).mpr right).2.1
  exact ops.cancel p.origin (add_chain p step sum right) left ▸ ops.commute p.origin sum

/- For y = x+w, write r, s, t for the pairings of (x,w), (w,x), (w,w).
The product identity is bd = uv + (rs + ut). -/
theorem hyperbolic_identity (p : Spine Q e f o) (c : Abelian Q e f)
    (br : Plus Q e f b r u) (ds : Plus Q e f d s u)
    (st : Plus Q e f s t z) (vz : Plus Q e f v z b)
    (prod : Times Q e f u v h) (cross : Times Q e f b d k)
    (rs : Times Q e f r s j) (ut : Times Q e f u t l)
    (gap : Plus Q e f j l n) : Plus Q e f h n k := by
  have ops := Seed.moves p.incidence p.moves
  have ru := (product_axes prod).1
  have rb := (product_axes cross).1
  have rs' := (product_axes rs).2
  obtain ⟨_,bs⟩ := p.product rb rs'
  obtain ⟨_,us⟩ := p.product ru rs'
  obtain ⟨_,ub⟩ := p.product ru rb
  obtain ⟨_,uz⟩ := p.product ru st.1
  have crosssum := p.left_dist ds cross bs (c ub)
  have diagsum := p.left_dist vz prod uz ub
  have inner := add_chain p (p.right_dist br bs rs us) gap (p.left_dist st us ut uz)
  obtain ⟨_,nh⟩ := ops.sum_exists p.origin gap.1 (product_axis prod)
  have rearranged := add_chain p inner nh (ops.commute p.origin diagsum)
  exact ops.cancel p.origin rearranged (ops.commute p.origin crosssum) ▸ ops.commute p.origin nh

theorem hyperbolic_terms (p : Spine Q e f o) (c : Abelian Q e f)
    (shift : IntrinsicSum Q x w y)
    (xx : Projective.form Q e false x x u) (yy : Projective.form Q e false y y v)
    (xy : Projective.form Q e false x y b) (yx : Projective.form Q e false y x d)
    (prod : Times Q e f u v h) (cross : Times Q e f b d k)
    (xw : Projective.pairing Q e x w r) (wx : Projective.pairing Q e w x s)
    (ww : Projective.pairing Q e w w t)
    (rs : Times Q e f r s j) (ut : Times Q e f u t l)
    (gap : Plus Q e f j l n) : Plus Q e f h n k := by
  have ops := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  obtain ⟨_,fxx,nu⟩ := xx
  obtain ⟨_,fxy,mb⟩ := xy
  obtain ⟨_,fyx,qd⟩ := yx
  obtain ⟨_,fyy,pv⟩ := yy
  obtain ⟨_,st⟩ := ops.sum_exists p.origin wx.1 ww.1
  have wy := add_second p shift wx ww st
  obtain ⟨_,nr⟩ := ops.sum_exists p.origin fxx.1 xw.1
  obtain ⟨_,ns⟩ := ops.sum_exists p.origin fxx.1 wx.1
  obtain ⟨_,mz⟩ := ops.sum_exists p.origin fxy.1 wy.1
  have br := hyperbolic_remainder p ((add _ _ _).mp nu) ((add _ _ _).mp mb)
    (pair_unique p (add_second p shift fxx xw nr) fxy ▸ nr)
  have ds := hyperbolic_remainder p ((add _ _ _).mp nu) ((add _ _ _).mp qd)
    (pair_unique p (add_first p shift fxx wx ns) fyx ▸ ns)
  have vz := hyperbolic_remainder p ((add _ _ _).mp mb) ((add _ _ _).mp pv)
    (pair_unique p (add_first p shift fxy wy mz) fyy ▸ mz)
  exact hyperbolic_identity p c br ds st vz prod cross rs ut gap

theorem hyperbolic_estimate (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (ix : UnitInterior Q x)
    (xx : Projective.form Q e false x x u) (yy : Projective.form Q e false y y v)
    (xy : Projective.form Q e false x y b) (yx : Projective.form Q e false y x d)
    (prod : Times Q e f u v h) (cross : Times Q e f b d k) :
    NormBelow Q e f h k ∧ (h=k ↔ SameRow Q x y) := by
  have ops := Seed.moves p.incidence p.moves
  have law := sum_laws p
  have central : NormsCentral Q e f := fun {_ _ _ _ _} _ _ _ m => c m
  obtain ⟨g,gg,sg,ng⟩ := (unit_interior_iff p a x).mp ix
  obtain ⟨_,_,_,unique⟩ := form_value p false x x
  obtain rfl := (unique _ gg).trans (unique _ xx).symm
  obtain ⟨w,shift⟩ := law.reversible.onto x y
  obtain ⟨r,_,xw,_⟩ := pair_value p x w
  obtain ⟨s,_,wx,_⟩ := pair_value p w x
  obtain ⟨t,_,ww,_⟩ := pair_value p w w
  obtain ⟨j,rs⟩ := p.product xw.1 wx.1
  obtain ⟨l,ut⟩ := p.product (product_axes prod).1 ww.1
  obtain ⟨n,gap⟩ := ops.sum_exists p.origin (product_axis rs) (product_axis ut)
  have total := hyperbolic_terms p c shift xx yy xy yx prod cross xw wx ww rs ut gap
  have adj := pair_hermitian p xw wx
  have sl := square_product p central sg (diagonal_square p a ww) ut
  refine ⟨⟨n,square_sum p a ⟨_,_,adj,rs⟩ sl gap,total⟩,?_⟩
  have zero := (law.reversible.zero p.origin x).2
  constructor
  · intro eq
    obtain ⟨_,_,al,ml⟩ := sl
    have hzero := (anisotropic p adj al rs ml gap ((norm_equal p total).mp eq)).2
    obtain rfl := p.pin hzero
    obtain rfl := p.incidence.rays.single ml (p.times_zero_left al.1)
    obtain rfl := cancel_factor p.incidence.rays ng ut (p.times_zero_right (product_axes prod).1)
    obtain rfl := p.pin (diagonal_null p ww)
    exact law.single zero shift
  intro same
  obtain rfl := p.pin (show Origin Q w from fun v hit => p.origin v ((law.cancel zero shift same v).mpr hit))
  obtain rfl := pair_unique p xw (pair_origin p _)
  obtain rfl := pair_unique p ww (origin_pair p _)
  obtain rfl := p.incidence.rays.single rs (p.times_zero_left wx.1)
  obtain rfl := p.incidence.rays.single ut (p.times_zero_right (product_axes prod).1)
  exact (norm_equal p total).mpr ((norm_equal p gap).mpr p.origin ▸ p.origin)

theorem hyperbolic_gap (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (ix : UnitInterior Q x)
    (xx : Projective.form Q e false x x u) (yy : Projective.form Q e false y y v)
    (xy : Projective.form Q e false x y b) (yx : Projective.form Q e false y x d)
    (prod : Times Q e f u v h) (cross : Times Q e f b d k) :
    NormBelow Q e f h k :=
  (hyperbolic_estimate p a c ix xx yy xy yx prod cross).1

theorem hyperbolic_equal (p : Spine Q e f o) (a : Anchor Q e) (c : Abelian Q e f)
    (ix : UnitInterior Q x)
    (xx : Projective.form Q e false x x u) (yy : Projective.form Q e false y y v)
    (xy : Projective.form Q e false x y b) (yx : Projective.form Q e false y x d)
    (prod : Times Q e f u v h) (cross : Times Q e f b d k) :
    h=k ↔ SameRow Q x y :=
  (hyperbolic_estimate p a c ix xx yy xy yx prod cross).2

#print axioms hyperbolic_remainder
#print axioms hyperbolic_identity
#print axioms hyperbolic_terms
#print axioms hyperbolic_estimate
#print axioms hyperbolic_gap
#print axioms hyperbolic_equal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
