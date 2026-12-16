import ReleaseReturn
/-! On the same ray, compact and hyperbolic diagonal outputs agree once
the squared radius q is carried to q/(1+q). The inverse of the output
is the cube of the remaining gap to the ball boundary. -/

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}


variable {q h : X}

/-- Realize a norm multiplier by an actual projective scaling of x. -/
theorem scale_square (p : Spine Q e f o) (ab : Abelian Q e f)
    (xx : Projective.pairing Q e x x q) (su : SquareValue Q e f u)
    (uq : Times Q e f u q t) :
    ∃ a b y, Adjoint Q e f a b ∧ Times Q e f a b u ∧
      ProjectiveScale Q e a x y ∧ Projective.pairing Q e y y t := by
  obtain ⟨a,b,adj,m⟩ := su
  obtain ⟨y,sc⟩ := scale_full p adj.radial x
  obtain ⟨v,aq⟩ := p.product adj.radial xx.1
  have yx := scale_pairing_left p sc xx aq
  obtain ⟨w,qb⟩ := p.product xx.1 adj.1
  obtain ⟨_,_,xy,_⟩ := pair_value p x y
  obtain rfl := adjoint_unique p (pair_hermitian p yx xy)
    (adj.product p (pair_hermitian p xx xx) aq qb)
  exact ⟨a,b,y,adj,m,sc,scale_pairing_left p sc xy (commute_reassociate p m (ab qb) uq)⟩

theorem ball_compact_unit (r : ReturnsAt K e f o) (k : K x x d) :
    d=e ↔ Origin (Links K) x := by
  obtain ⟨p,anc,ab,ag⟩ := Release.geometry r
  have hx := (ag _ _ _).mp k
  constructor
  · intro eq
    subst d
    obtain ⟨_,_,xx,_⟩ := pair_value p x x
    obtain ⟨d,b,dual,inc,_,bd,_⟩ := Growth.cube_above p anc ab xx
    obtain rfl := compact_single p hx dual
    have step := (Seed.moves p.incidence p.moves).commute p.origin inc
    have pin := norm_antisymm p ⟨_,diagonal_square p anc xx,step⟩ bd
    have zero := (norm_equal p step).mp pin
    exact diagonal_zero p anc (p.pin zero ▸ xx)
  intro ho
  have pin := p.pin ho
  subst x
  exact compact_single p hx (compact_at_origin p o).1

theorem ball_weight_unit (r : ReturnsAt K e f o) (k : K x x d)
    (inv : Times (Links K) e f d w e) : w=e ↔ Origin (Links K) x := by
  have p := (Release.geometry r).1
  apply Iff.trans _ (ball_compact_unit r k)
  constructor
  · rintro rfl
    exact p.cancel_right p.unit inv (p.unit_left (.inl rfl))
  rintro rfl
  exact PencilMoves.cancel_factor p.incidence.rays p.unit inv (p.unit_left (.inl rfl))

/-- h = 1+q, u = 1/h, t = uq. The normalized point lies inside the
    native ball, has squared norm t and is obtained by scaling x.
    The negative dual outputs d at this point and w = u³ = 1/d. -/
theorem ball_coordinates (r : ReturnsAt K e f o) (k : K x x d) :
    let Q := Links K
    ∃ y w q t h u a b, Projective.pairing Q e x x q ∧ Plus Q e f e q h ∧
      Times Q e f h u e ∧ Times Q e f u q t ∧ Plus Q e f t u e ∧
      Adjoint Q e f a b ∧ Times Q e f a b u ∧ ProjectiveScale Q e a x y ∧
      Projective.pairing Q e y y t ∧ UnitInterior Q y ∧
      Dual Q e false y y d ∧ Cube Q e u w ∧ Times Q e f d w e ∧
      (Origin Q y ↔ Origin Q x) ∧ (w=e ↔ Origin Q x) := by
  intro Q
  obtain ⟨p,anc,ab,ag⟩ := Release.geometry r
  obtain ⟨h,⟨q,xx,sum⟩,cu⟩ := (ag _ _ _).mp k
  have add := (p.incidence.projective_plus p.moves _ _ _).mp sum
  have sq := diagonal_square p anc xx
  have se := unit_square p
  have sh := square_sum p anc se sq add
  have nh := norm_sum_live p se sq p.unit add
  obtain ⟨u,ru,nu,hu,uh,_⟩ := p.two_sided_inverse add.1 nh
  have su := square_inverse p (unit_central ab) sh hu
  obtain ⟨t,uq⟩ := p.product ru xx.1
  have tu := (Seed.moves p.incidence p.moves).commute p.origin
    (p.left_dist add (p.unit_right ru) uq uh)
  obtain ⟨a,b,y,adj,m,sc,yy⟩ := scale_square p ab xx su uq
  have interior := (unit_less p anc yy).mpr ⟨⟨u,su,tu⟩,(norm_strict p tu).mpr nu⟩
  obtain ⟨v,square⟩ := p.product ru ru
  obtain ⟨w,cube⟩ := p.product (product_axis square) ru
  have mul := p.incidence.projective_times p.moves
  have cw : Cube Q e u w := ⟨v,(mul _ _ _).mpr square,(mul _ _ _).mpr cube⟩
  have one := (mul _ _ _).mpr (p.unit_left (.inl rfl))
  have dw := cube_product p ab hu cu cw (show Cube Q e e e from ⟨e,one,one⟩)
  have hyper : Dual Q e false y y d :=
    ⟨u,⟨t,yy,(p.incidence.projective_plus p.moves _ _ _).mpr tu⟩,w,cw,
      Or.inr ((mul _ _ _).mpr (ab dw))⟩
  refine ⟨y,w,q,t,h,u,a,b,xx,add,hu,uq,tu,adj,m,sc,yy,interior,hyper,cw,dw,?_,
    ball_weight_unit r k dw⟩
  constructor
  · intro oy
    have py := p.pin oy
    subst y
    have pt := pair_unique p yy (origin_pair p o)
    subst t
    have qo := PencilMoves.cancel_factor p.incidence.rays nu uq (p.times_zero_right ru)
    exact diagonal_zero p anc (qo ▸ xx)
  intro ox
  have px := p.pin ox
  subst x
  have pq := pair_unique p xx (origin_pair p o)
  subst q
  have to' := p.incidence.rays.single uq (p.times_zero_right ru)
  exact diagonal_zero p anc (to' ▸ yy)

theorem ball (r : ReturnsAt K e f o) (k : K x x d) :
    ∃ y w, UnitInterior (Links K) y ∧ Dual (Links K) e false y y d ∧
      Times (Links K) e f d w e := by
  obtain ⟨y,w,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,i,g,_,inv,_⟩ := ball_coordinates r k
  exact ⟨y,w,i,g,inv⟩

/-- Every interior point has its hyperbolic reading realized by a
    compact comparison, by scaling with squared multiplier 1/(1−t). -/
theorem ball_reverse (r : ReturnsAt K e f o) (inside : UnitInterior (Links K) y)
    (hd : Dual (Links K) e false y y d) :
    ∃ x a, ProjectiveScale (Links K) e a y x ∧ K x x d := by
  obtain ⟨p,anc,ab,ag⟩ := Release.geometry r
  obtain ⟨u,form,su,nu⟩ := (unit_interior_iff p anc y).mp inside
  obtain ⟨t,yy,tu⟩ := form
  obtain ⟨h,rh,_,uh,hu,_⟩ := p.two_sided_inverse (norm_square_fixed p su).1 nu
  have sh := square_inverse p (unit_central ab) su uh
  obtain ⟨q,ht⟩ := p.product rh yy.1
  obtain ⟨a,_,x,_,_,sc,xx⟩ := scale_square p ab yy sh ht
  have add := p.left_dist ((p.incidence.projective_plus p.moves _ _ _).mp tu) ht hu
    (p.unit_right rh)
  have sum := (p.incidence.projective_plus p.moves _ _ _).mpr
    ((Seed.moves p.incidence p.moves).commute p.origin add)
  have mul := p.incidence.projective_times p.moves
  obtain ⟨v,vv⟩ := p.product rh rh
  obtain ⟨z,vh⟩ := p.product (product_axis vv) rh
  have cz : Cube (Links K) e h z := ⟨v,(mul _ _ _).mpr vv,(mul _ _ _).mpr vh⟩
  obtain ⟨b,uu⟩ := p.product (norm_square_fixed p su).1 (norm_square_fixed p su).1
  obtain ⟨w,bu⟩ := p.product (product_axis uu) (norm_square_fixed p su).1
  have cw : Cube (Links K) e u w := ⟨b,(mul _ _ _).mpr uu,(mul _ _ _).mpr bu⟩
  have one := (mul _ _ _).mpr (p.unit_left (.inl rfl))
  have wz := cube_product p ab uh cw cz (show Cube (Links K) e e e from ⟨e,one,one⟩)
  have neg : Dual (Links K) e false y y z := ⟨u,⟨t,yy,tu⟩,w,cw,Or.inr ((mul _ _ _).mpr wz)⟩
  obtain ⟨_,_,_,only⟩ := Polar.dual_value p anc ab false y y
  have eq := (only _ neg).trans (only _ hd).symm
  exact ⟨x,a,sc,(ag _ _ _).mpr ⟨h,⟨q,xx,sum⟩,eq ▸ cz⟩⟩

theorem ball_range (r : ReturnsAt K e f o) (d : X) :
    (∃ x, K x x d) ↔ ∃ y, UnitInterior (Links K) y ∧ Dual (Links K) e false y y d := by
  constructor
  · rintro ⟨_,k⟩
    obtain ⟨y,_,i,h,_⟩ := ball r k
    exact ⟨y,i,h⟩
  rintro ⟨_,i,h⟩
  obtain ⟨x,_,_,k⟩ := ball_reverse r i h
  exact ⟨x,k⟩

#print axioms ball_reverse
#print axioms ball_range
#print axioms scale_square
#print axioms ball_compact_unit
#print axioms ball_weight_unit
#print axioms ball_coordinates
#print axioms ball
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature

