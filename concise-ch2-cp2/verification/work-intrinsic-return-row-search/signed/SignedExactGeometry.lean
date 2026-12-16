import SignedExactBits
import SignedComparison

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

variable {sign : Bool}

/-- The axis test upgrades both normalized outputs to literal points.
    It does not identify arbitrary points of the ambient plane. -/
theorem hs_exact_read_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : hs_read Q e o sign a x b y q t) :
    ∀ i j, hs_read Q e o sign a x b y i j ↔ i = q ∧ j = t := by
  obtain ⟨_,sq,st,_⟩ := hs_laws w h
  intro i j
  constructor
  · intro g
    obtain ⟨r,s⟩ := hs_read_unique w g h
    exact ⟨pin (rw_exact pin (am_star_axis w sq)) r,
      pin (rw_exact pin (am_star_axis w st)) s⟩
  rintro ⟨iq,jt⟩
  subst i
  subst j
  exact h

/-- The two diagonal tests are necessary and sufficient. The
    complementary readings are self-adjoint and detect incidence. -/
theorem hs_exact_point_test (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sign : Bool) (ra : Aligned Q e a) (rb : Aligned Q e b) (x y : X) :
    ((¬ hs_pair Q e o sign a x a x o) ∧ (¬ hs_pair Q e o sign b y b y o)) ↔
      ∃ q t, (∀ i j, hs_read Q e o sign a x b y i j ↔ i = q ∧ j = t) ∧
        IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t ∧
        (t = o ↔ hs_pair Q e o sign a x b y o) ∧
        (q = e ↔ hs_pair Q e o sign a x b y o) := by
  refine (hs_domain w ra rb).symm.trans ?_
  constructor
  · rintro ⟨q,t,h⟩
    obtain ⟨sum,sq,st,inc,unit⟩ := hs_laws w h
    have zero : t = o ↔ SameRow Q t o := by
      refine ⟨?_,fun r => pin (rw_exact pin (am_null w)) r⟩
      rintro rfl
      exact am_refl
    have one : q = e ↔ SameRow Q q e := by
      refine ⟨?_,fun r => pin (.inl rfl) r⟩
      rintro rfl
      exact am_refl
    exact ⟨q,t,hs_exact_read_unique w pin h,sum,sq,st,zero.trans inc,one.trans unit⟩
  rintro ⟨q,t,only,_⟩
  exact ⟨q,t,(only q t).mpr ⟨rfl,rfl⟩⟩

/-- The line test uses the original point pairs. Pole witnesses
    are constructed before reducing the result to point quadrance. -/
theorem hs_exact_line_test (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sign : Bool) (ra : Aligned Q e a) (rb : Aligned Q e b)
    (rc : Aligned Q e c) (rd : Aligned Q e d) (x y u v : X) :
    ((¬ hp_exterior Q e o sign a x b y a x b y o) ∧
      (¬ hp_exterior Q e o sign c u d v c u d v o)) ↔
      ∃ q t, (∀ i j, hp_line Q e o sign a x b y c u d v i j ↔ i = q ∧ j = t) ∧
        IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t := by
  refine (hp_domain_points w sign ra rb rc rd x y u v).symm.trans ?_
  constructor
  · rintro ⟨q,t,h⟩
    obtain ⟨_,_,xa⟩ := hp_resolve w ra x
    obtain ⟨_,_,yb⟩ := hp_resolve w rb y
    obtain ⟨_,_,uc⟩ := hp_resolve w rc u
    obtain ⟨_,_,vd⟩ := hp_resolve w rd v
    obtain ⟨_,_,left⟩ := hp_polar_total w sign xa yb
    obtain ⟨_,_,right⟩ := hp_polar_total w sign uc vd
    have read := (hp_line_iff w left right).mp h
    obtain ⟨sum,sq,st,_⟩ := hs_laws w read
    exact ⟨q,t,fun i j => (hp_line_iff w left right).trans
      (hs_exact_read_unique w pin read i j),sum,sq,st⟩
  rintro ⟨q,t,only,_⟩
  exact ⟨q,t,(only q t).mpr ⟨rfl,rfl⟩⟩

/-- An arbitrary second presentation of these tables must use the
    original unit and origin. Every signed measurement graph agrees
    pointwise, including the cases with no normalized reading. -/
theorem hs_exact_metric_return (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : rax_solution R i K L) :
    i = e ∧ Origin R o ∧
    (∀ sign a x b y r, hs_pair Q e o sign a x b y r ↔ hs_pair R i o sign a x b y r) ∧
    (∀ sign a x b y q t, hs_read Q e o sign a x b y q t ↔ hs_read R i o sign a x b y q t) ∧
    (∀ sign a x b y c u d v q t,
      hp_line Q e o sign a x b y c u d v q t ↔ hp_line R i o sign a x b y c u d v q t) := by
  obtain ⟨j,_,_,_,_,g,p,r⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨ei,oj,add,_,mul,_,rows,inv,pair,read⟩ := hs_comparison_unique w k l g p r
  have ie := pin (.inl rfl) (am_rev ei)
  have jo := pin (rw_exact pin (am_null w)) (am_rev oj)
  subst i
  subst j
  have exterior (sign : Bool) (a x b y c u d v z : X) :
      hp_exterior Q e o sign a x b y c u d v z ↔
      hp_exterior R e o sign a x b y c u d v z := by
    constructor
    · rintro ⟨i,j,k,l,ac,ad,bc,bd,m,n,il,jk,s⟩
      exact ⟨i,j,k,l,(pair sign a x c u i).mp ac,(pair sign a x d v j).mp ad,
        (pair sign b y c u k).mp bc,(pair sign b y d v l).mp bd,
        m,n,(mul i l m).mp il,(mul j k n).mp jk,(add n z m).mp s⟩
    rintro ⟨i,j,k,l,ac,ad,bc,bd,m,n,il,jk,s⟩
    exact ⟨i,j,k,l,(pair sign a x c u i).mpr ac,(pair sign a x d v j).mpr ad,
      (pair sign b y c u k).mpr bc,(pair sign b y d v l).mpr bd,
      m,n,(mul i l m).mpr il,(mul j k n).mpr jk,(add n z m).mpr s⟩
  refine ⟨rfl,ra_origin g,pair,read,?_⟩
  intro sign a x b y c u d v q t
  have aa := exterior sign a x b y a x b y
  have bb := exterior sign c u d v c u d v
  have ab := exterior sign a x b y c u d v
  have ba := exterior sign c u d v a x b y
  constructor
  · rintro ⟨i,j,k,l,m,n,h,g,p,r,ij,kl,live,⟨z,mz,nz⟩,sum⟩
    exact ⟨i,j,k,l,m,n,(aa i).mp h,(bb j).mp g,(ab k).mp p,(ba l).mp r,
      (mul i j m).mp ij,(mul k l n).mp kl,fun a => live ((rows m o).mpr a),
      ⟨z,(inv m z).mp mz,(mul n z t).mp nz⟩,(add q t e).mp sum⟩
  rintro ⟨i,j,k,l,m,n,h,g,p,r,ij,kl,live,⟨z,mz,nz⟩,sum⟩
  exact ⟨i,j,k,l,m,n,(aa i).mpr h,(bb j).mpr g,(ab k).mpr p,(ba l).mpr r,
    (mul i j m).mpr ij,(mul k l n).mpr kl,fun a => live ((rows m o).mp a),
    ⟨z,(inv m z).mpr mz,(mul n z t).mpr nz⟩,(add q t e).mpr sum⟩

/-- Contractions and the returned reciprocal table identify the
    largest region free of poles. There the actual reciprocal works
    in both orders. The blank convention is unnecessary there. -/
theorem hs_exact_region (w : rw_marked Q e o f M D P)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    rball_closed Q e o (rball Q e o) ∧
    (∀ x y, rball Q e o x → rball Q e o y → ¬ L x y o) ∧
    (∀ S : X → Prop, rball_closed Q e o S →
      (∀ x y, S x → S y → ¬ L x y o) → ∀ x, S x → rball Q e o x) ∧
    ∀ x y z, rball Q e o x → rball Q e o y → L x y z →
      ∃ a b c, ap_value Q e o x y a ∧ IntrinsicSum Q a b o ∧ ac_shift Q e o b c ∧
        am_mul Q e o c z e ∧ am_mul Q e o z c e := by
  have pole (x y : X) := (l x y o).trans (rball_pole_iff w)
  refine ⟨rball_contract w,fun x y hx hy h => rball_avoid w hx hy ((pole x y).mp h),?_,?_⟩
  · intro S closed safe x hx
    exact rball_greatest w closed
      (fun {i j} hi hj a => safe i j hi hj ((pole i j).mpr a)) hx
  intro x y z hx hy h
  exact ((rball_regular w hx hy).2 z ((l x y z).mp h)).2

/-- One input supplies both graphs, the domain tests, and the common
    unit for every presentation of those two graphs. -/
theorem hs_exact_geometry (h : Concise.ContactInput.datum Q) :
    ∃ e o f K L, rax_solution Q e K L ∧ DistinctAxis Q e ∧ Origin Q o ∧
    (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∧
    (∀ x y z, L x y z ↔ ac_partner Q e o x y z) ∧
    (∀ a x, hs_pair Q e o true a x a x o ↔ a = o ∧ x = o) ∧
    (∀ x y, ∃ q t, hs_read Q e o true e x e y q t) ∧
    (∀ x y, rball Q e o x → rball Q e o y → ∃ q t, hs_read Q e o false e x e y q t) ∧
    (¬ ∃ q t, hs_read Q e o false e e e e q t) ∧
    (¬ ∃ q t, hp_line Q e o false e e o f e e o f q t) ∧
    (∃ q t, hp_line Q e o true e e o f e e o f q t) ∧
    rball Q e o o ∧ (∃ x, rball Q e o x ∧ x ≠ o) ∧ ¬ rball Q e o e ∧
    (∀ sign a b, Aligned Q e a → Aligned Q e b → ∀ x y,
    ((¬ hs_pair Q e o sign a x a x o) ∧ (¬ hs_pair Q e o sign b y b y o)) ↔
      ∃ q t, (∀ i j, hs_read Q e o sign a x b y i j ↔ i = q ∧ j = t) ∧
        IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t ∧
        (t = o ↔ hs_pair Q e o sign a x b y o) ∧
        (q = e ↔ hs_pair Q e o sign a x b y o)) ∧
    (∀ sign a b c d, Aligned Q e a → Aligned Q e b → Aligned Q e c → Aligned Q e d →
      ∀ x y u v,
    ((¬ hp_exterior Q e o sign a x b y a x b y o) ∧
      (¬ hp_exterior Q e o sign c u d v c u d v o)) ↔
      ∃ q t, (∀ i j, hp_line Q e o sign a x b y c u d v i j ↔ i = q ∧ j = t) ∧
        IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t) ∧
    (rball_closed Q e o (rball Q e o) ∧
    (∀ x y, rball Q e o x → rball Q e o y → ¬ L x y o) ∧
    (∀ S : X → Prop, rball_closed Q e o S →
      (∀ x y, S x → S y → ¬ L x y o) → ∀ x, S x → rball Q e o x) ∧
    ∀ x y z, rball Q e o x → rball Q e o y → L x y z →
      ∃ a b c, ap_value Q e o x y a ∧ IntrinsicSum Q a b o ∧ ac_shift Q e o b c ∧
        am_mul Q e o c z e ∧ am_mul Q e o z c e) ∧
    ∀ R i, rax_solution R i K L →
    i = e ∧ Origin R o ∧
    (∀ sign a x b y r, hs_pair Q e o sign a x b y r ↔ hs_pair R i o sign a x b y r) ∧
    (∀ sign a x b y q t, hs_read Q e o sign a x b y q t ↔ hs_read R i o sign a x b y q t) ∧
    (∀ sign a x b y c u d v q t,
      hp_line Q e o sign a x b y c u d v q t ↔ hp_line R i o sign a x b y c u d v q t) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨_,_,_,miss,hit⟩ := hp_boundary_line w
  obtain ⟨v,inside,live⟩ := rball_nonzero w
  have row (a : X) : SameRow Q a o ↔ a = o := by
    refine ⟨fun r => pin (rw_exact pin (am_null w)) r,?_⟩
    rintro rfl
    exact am_refl
  refine ⟨e,o,f,K,L,s,pin,ra_origin w,k,l,?_,hs_affine_compact w,?_,(hs_null_unit w).2,
    miss,hit,rball_origin w,⟨v,inside,fun eq => live ((row v).mpr eq)⟩,
    fun he => rball_avoid w he he (ap_scalar w am_unit),
    fun sign _ _ => hs_exact_point_test w pin sign,
    fun sign _ _ _ _ => hs_exact_line_test w pin sign,hs_exact_region w l,
    fun _ _ => hs_exact_metric_return w pin k l⟩
  · intro a x
    exact (hs_anisotropic w).trans
      ⟨fun p => ⟨(row a).mp p.1,(row x).mp p.2⟩,
       fun p => ⟨(row a).mpr p.1,(row x).mpr p.2⟩⟩
  intro x y hx hy
  obtain ⟨q,t,r,_⟩ := hs_affine_ball w hx hy
  exact ⟨q,t,r⟩

/-- Both kinds of measurement occur in a constructed model.
    The same inputs also witness the two boundary exclusions. -/
theorem hs_exact_geometry_model :
    ∃ (Y : Type) (Q : Y → Y → Prop) (e o f : Y) (K L : Y → Y → Y → Prop),
      Concise.ContactInput.datum Q ∧ rax_solution Q e K L ∧ Origin Q o ∧
      (∀ x y, ∃ q t, hs_read Q e o true e x e y q t) ∧
      (∃ x, x ≠ o ∧ rball Q e o x ∧ ∃ q t, hs_read Q e o false e o e x q t) ∧
      (¬ ∃ q t, hs_read Q e o false e e e e q t) ∧
      (¬ ∃ q t, hp_line Q e o false e e o f e e o f q t) ∧
      ∃ q t, hp_line Q e o true e e o f e e o f q t := by
  obtain ⟨Y,Q,h⟩ := sgl_exists
  obtain ⟨e,o,f,K,L,s,_,z,_,_,_,all,ball,null,miss,hit,ho,⟨x,hx,nx⟩,_⟩ := hs_exact_geometry h
  exact ⟨Y,Q,e,o,f,K,L,h,s,z,all,⟨x,nx,hx,ball o x ho hx⟩,null,miss,hit⟩

#print axioms hs_exact_read_unique
#print axioms hs_exact_point_test
#print axioms hs_exact_line_test
#print axioms hs_exact_metric_return
#print axioms hs_exact_region
#print axioms hs_exact_geometry
#print axioms hs_exact_geometry_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
