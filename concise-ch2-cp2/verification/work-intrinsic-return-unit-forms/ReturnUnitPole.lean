import ReturnUnitExterior

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

open HistoricalGram

namespace UnitExterior
variable {s : mg_side Q e f} {q r : X} {A B C F U V W : X × X × X}
variable {L M N R S T H J P : X × X}


theorem oriented_adj (p : Spine Q e f o) (comm : Abelian Q e f)
    (a : Adjoint Q e f L.1 R.1) (b : Adjoint Q e f L.2 R.2)
    (c : Adjoint Q e f M.1 S.1) (d : Adjoint Q e f M.2 S.2)
    (x : oriented Q e f s L M u) (y : oriented Q e f s R S v) : Adjoint Q e f u v := by
  rcases mg_cases p s with pos|neg
  · exact minor_adj p comm a b c d (oriented_pos p pos x) (oriented_pos p pos y)
  exact minor_adj p comm c d a b (oriented_neg p comm neg x) (oriented_neg p comm neg y)

theorem wedge_adj (p : Spine Q e f o) (comm : Abelian Q e f)
    (ac : hg_star Q e f A C) (bf : hg_star Q e f B F)
    (x : wedge Q e f s A B U) (y : wedge Q e f s C F V) : hg_star Q e f U V :=
  ⟨minor_adj p comm (L:=(A.2.1,B.2.1)) (M:=(A.2.2,B.2.2)) (R:=(C.2.1,F.2.1)) (S:=(C.2.2,F.2.2))
      ac.2.1 bf.2.1 ac.2.2 bf.2.2 x.1 y.1,
    oriented_adj p comm (L:=(A.2.2,B.2.2)) (M:=(A.1,B.1)) (R:=(C.2.2,F.2.2)) (S:=(C.1,F.1))
      ac.2.2 bf.2.2 ac.1 bf.1 x.2.1 y.2.1,
    oriented_adj p comm (L:=(A.1,B.1)) (M:=(A.2.1,B.2.1)) (R:=(C.1,F.1)) (S:=(C.2.1,F.2.1))
      ac.1 bf.1 ac.2.1 bf.2.1 x.2.2 y.2.2⟩

theorem mixed_oriented (p : Spine Q e f o) (comm : Abelian Q e f)
    (ah : scale Q e f a H L) (bh : scale Q e f b H R)
    (cj : scale Q e f c J M) (dj : scale Q e f d J S)
    (abcd : oriented Q e f s (a,b) (c,d) x) (hj : oriented Q e f s H J y)
    (xy : Times Q e f x y z) : mixed Q e f L R M S z := by
  rcases mg_cases p s with pos|neg
  · exact mixed_product p comm ah bh cj dj (oriented_pos p pos abcd) (oriented_pos p pos hj) xy
  exact mixed_reverse p (mixed_product p comm cj dj ah bh
    (oriented_neg p comm neg abcd) (oriented_neg p comm neg hj) xy)

theorem slot_times (p : Spine Q e f o) (star : Adjoint Q e f b c)
    (val : hg_slot Q e f a b u) : Times Q e f a c u := by
  obtain ⟨_,h,t⟩ := val
  exact adjoint_unique p h star ▸ t

theorem split_row (p : Spine Q e f o) (cu : hg_star Q e f C U) (fv : hg_star Q e f F V)
    (ac : mg_form Q e f s A C i) (af : mg_form Q e f s A F j) :
    ∃ L M N H, scale Q e f A.1 (U.1,V.1) L ∧ scale Q e f A.2.1 (U.2.1,V.2.1) M ∧
      scale Q e f A.2.2 (U.2.2,V.2.2) N ∧ row_sum Q e f M N H ∧ combine Q e f s L H (i,j) := by
  obtain ⟨a,b,c,d,x,y,z,add,sg⟩ := ac
  obtain ⟨a',b',c',d',x',y',z',add',sg'⟩ := af
  exact ⟨(a,a'),(b,b'),(c,c'),(d,d'),⟨slot_times p cu.1 x,slot_times p fv.1 x'⟩,
    ⟨slot_times p cu.2.1 y,slot_times p fv.2.1 y'⟩,⟨slot_times p cu.2.2 z,slot_times p fv.2.2 z'⟩,
    ⟨add,add'⟩,sg,sg'⟩

/-- Signed Cauchy–Binet in three coordinates. The two orientations of
each signed minor cancel in its product with the corresponding conjugate. -/
theorem cauchy_binet (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C) (hf : hg_vector Q e F)
    (left : wedge Q e f s A B U) (right : wedge Q e f s C F V)
    (g : mg_form Q e f s U V u) : pairing Q e f s A B C F u := by
  obtain ⟨C₁,cu,_⟩ := hg_star_exists p hc
  obtain ⟨F₁,fv,_⟩ := hg_star_exists p hf
  obtain ⟨_,_,dual⟩ := wedge_value p s
    (show hg_vector Q e C₁ from ⟨cu.1.1,cu.2.1.1,cu.2.2.1⟩)
    (show hg_vector Q e F₁ from ⟨fv.1.1,fv.2.1.1,fv.2.2.1⟩)
  have star := wedge_adj p comm cu fv right dual
  obtain ⟨_,_,ac⟩ := mg_value p s ha hc
  obtain ⟨_,_,af⟩ := mg_value p s ha hf
  obtain ⟨_,_,bc⟩ := mg_value p s hb hc
  obtain ⟨_,_,bf⟩ := mg_value p s hb hf
  obtain ⟨_,_,_,_,a0,a1,a2,at',as'⟩ := split_row p cu fv ac af
  obtain ⟨_,_,_,_,b0,b1,b2,bt,bs⟩ := split_row p cu fv bc bf
  obtain ⟨_,_,_,_,x,y,z,plus,sign⟩ := g
  have xy := two_blocks p comm a1 b1 a2 b2 at' bt left.1 dual.1 (slot_times p star.1 x)
  have zx := mixed_oriented p comm a2 b2 a0 b0 left.2.1 dual.2.1 (slot_times p star.2.1 y)
  have xz := mixed_oriented p comm a0 b0 a1 b1 left.2.2 dual.2.2 (slot_times p star.2.2 z)
  have ops := Seed.moves p.incidence p.moves
  have mix := mixed_sum p comm xz (mixed_reverse p zx) at' bt (ops.commute p.origin plus)
  exact ⟨_,_,_,_,ac,af,bc,bf,minor_combine p comm as' bs (minor_rank_one p comm a0 b0) xy mix
    (ops.commute p.origin (ops.plus_zero (hg_slot_axis x) p.origin)) sign⟩

/-- With the conjugate in the second slot, pairing the poles yields the
*reversed* exterior pairing. No nonzero requirements enter this identity. -/
theorem mixed_lagrange (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C) (hf : hg_vector Q e F)
    (l : pole Q e f s A B U) (r : pole Q e f s C F V) :
    mg_form Q e f s U V u ↔ pairing Q e f s C F A B u := by
  obtain ⟨W₁,w,h⟩ := l
  obtain ⟨W₂,t,k⟩ := r
  obtain ⟨_,_,g⟩ := mg_value p s
    (show hg_vector Q e W₂ from ⟨k.1.radial,k.2.1.radial,k.2.2.radial⟩)
    (show hg_vector Q e W₁ from ⟨h.1.radial,h.2.1.radial,h.2.2.radial⟩)
  have val := cauchy_binet p comm hc hf ha hb t w g
  have poles := mg_star_form p comm k h g
  exact ⟨fun k' => mg_unique p poles k' ▸ val,fun h' => pairing_unique p val h' ▸ poles⟩

theorem pole_norm (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (l : pole Q e f s A B U) :
    mg_form Q e f s U U u ↔ pairing Q e f s A B A B u :=
  mixed_lagrange p comm ha hb ha hb l l

/-- Read the two projection measurements on the constructed poles.
The first reading is the historical polar-line spread. -/
def polar (Q : X → X → Prop) (e f o : X) (s : mg_side Q e f) (A B C F : X × X × X) (q t : X) :=
  ∃ U V, pole Q e f s A B U ∧ pole Q e f s C F V ∧ mg_read Q e f o s U V q t

/-- The numerator is the exterior pairing times its adjoint. The denominator
is the product of the two Gram determinants, required to be nonzero. -/
def eta (Q : X → X → Prop) (e f : X) (s : mg_side Q e f) (A B C F : X × X × X) (t : X) :=
  ∃ u v a b d c, pairing Q e f s A B A B u ∧ pairing Q e f s C F C F v ∧
    pairing Q e f s A B C F a ∧ Adjoint Q e f a b ∧ Times Q e f u v d ∧
    ¬ Origin Q d ∧ Times Q e f a b c ∧ Times Q e f t d c

theorem polar_iff (p : Spine Q e f o) (l : pole Q e f s A B U) (r : pole Q e f s C F V) :
    polar Q e f o s A B C F q t ↔ mg_read Q e f o s U V q t := by
  refine ⟨?_,fun h => ⟨_,_,l,r,h⟩⟩
  rintro ⟨_,_,a',b',g⟩
  obtain rfl := pole_unique p l a'
  obtain rfl := pole_unique p r b'
  exact g

theorem exterior_modulus_eq_pole_modulus (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C) (hf : hg_vector Q e F)
    (l : pole Q e f s A B U) (r : pole Q e f s C F V)
    (uu : mg_form Q e f s U U u) (vv : mg_form Q e f s V V v)
    (uv : mg_form Q e f s U V a) (vu : mg_form Q e f s V U b)
    (den : Times Q e f u v d) (num : Times Q e f a b c) :
    eta Q e f s A B C F t ↔ ¬ Origin Q d ∧ Times Q e f t d c := by
  have x := (pole_norm p comm ha hb l).mp uu
  have y := (pole_norm p comm hc hf r).mp vv
  have z := (mixed_lagrange p comm hc hf ha hb r l).mp vu
  have star := mg_adj p vu uv
  refine ⟨?_,fun h => ⟨_,_,_,_,_,_,x,y,z,star,den,h.1,comm num,h.2⟩⟩
  rintro ⟨_,_,_,_,_,_,i,j,k,g,n,live,m',val⟩
  obtain rfl := pairing_unique p x i
  obtain rfl := pairing_unique p y j
  obtain rfl := pairing_unique p z k
  obtain rfl := adjoint_unique p star g
  obtain rfl := p.incidence.rays.single den n
  obtain rfl := p.incidence.rays.single (comm num) m'
  exact ⟨live,val⟩

theorem polarLineSpread_formula (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C) (hf : hg_vector Q e F) :
    polar Q e f o s A B C F q t ↔ eta Q e f s A B C F t ∧ Plus Q e f t q e := by
  obtain ⟨_,l,_⟩ := pole_value p s ha hb
  obtain ⟨_,r,_⟩ := pole_value p s hc hf
  have hu := pole_vector l
  have hv := pole_vector r
  obtain ⟨_,ru,uu⟩ := mg_value p s hu hu
  obtain ⟨_,rv,vv⟩ := mg_value p s hv hv
  obtain ⟨_,ra,uv⟩ := mg_value p s hu hv
  obtain ⟨_,rb,vu⟩ := mg_value p s hv hu
  obtain ⟨_,den⟩ := p.product ru rv
  obtain ⟨_,num⟩ := p.product ra rb
  have h := exterior_modulus_eq_pole_modulus p comm (t:=t) ha hb hc hf l r uu vv uv vu den num
  apply (polar_iff p l r).trans
  apply (mg_gram p comm hu hv uu vv uv vu den num).trans
  exact ⟨fun g => ⟨h.mpr ⟨g.1,g.2.2⟩,g.2.1⟩,fun g => ⟨(h.mp g.1).1,g.2,(h.mp g.1).2⟩⟩

theorem line_domain (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C) (hf : hg_vector Q e F)
    (x : pairing Q e f s A B A B u) (y : pairing Q e f s C F C F v) :
    (¬ Origin Q u ∧ ¬ Origin Q v) ↔ ∃ q t, polar Q e f o s A B C F q t ∧
      (∀ i j, polar Q e f o s A B C F i j → i=q ∧ j=t) ∧
      Plus Q e f q t e ∧ Adjoint Q e f q q ∧ Adjoint Q e f t t := by
  obtain ⟨_,l,_⟩ := pole_value p s ha hb
  obtain ⟨_,r,_⟩ := pole_value p s hc hf
  have h := mg_domain p comm (pole_vector l) (pole_vector r)
    ((pole_norm p comm ha hb l).mpr x) ((pole_norm p comm hc hf r).mpr y)
  constructor
  · intro live
    obtain ⟨_,_,g,one,add,a',b',_⟩ := h.mp live
    exact ⟨_,_,(polar_iff p l r).mpr g,fun _ _ m' => one _ _ ((polar_iff p l r).mp m'),add,a',b'⟩
  rintro ⟨_,_,g,_⟩
  obtain ⟨_,_,_,_,_,_,_,uu,vv,nu,nv,_⟩ := (polar_iff p l r).mp g
  exact ⟨pairing_unique p ((pole_norm p comm ha hb l).mp uu) x ▸ nu,
    pairing_unique p ((pole_norm p comm hc hf r).mp vv) y ▸ nv⟩

/-- A single row of (A',B')=(A,B)M, where R and S are the rows of M. -/
def apply_row (Q : X → X → Prop) (e f : X) (R S : X × X) (a b i j : X) :=
  ∃ L M, scale Q e f a R L ∧ scale Q e f b S M ∧ row_sum Q e f L M (i,j)

def transform (Q : X → X → Prop) (e f : X) (R S : X × X) (A B C F : X × X × X) :=
  apply_row Q e f R S A.1 B.1 C.1 F.1 ∧
  apply_row Q e f R S A.2.1 B.2.1 C.2.1 F.2.1 ∧
  apply_row Q e f R S A.2.2 B.2.2 C.2.2 F.2.2

theorem apply_value (p : Spine Q e f o) (r : row Q e R) (s' : row Q e S)
    (ha : Radial Q e a) (hb : Radial Q e b) : ∃ i j, apply_row Q e f R S a b i j := by
  obtain ⟨x,ax⟩ := p.product ha r.1
  obtain ⟨y,ay⟩ := p.product ha r.2
  obtain ⟨z,bz⟩ := p.product hb s'.1
  obtain ⟨w,bw⟩ := p.product hb s'.2
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,first⟩ := ops.sum_exists p.origin (product_axis ax) (product_axis bz)
  obtain ⟨_,second⟩ := ops.sum_exists p.origin (product_axis ay) (product_axis bw)
  exact ⟨_,_,(x,y),(z,w),⟨ax,ay⟩,⟨bz,bw⟩,first,second⟩

theorem change_value (p : Spine Q e f o) (r : row Q e R) (s' : row Q e S)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) :
    ∃ C F, transform Q e f R S A B C F := by
  obtain ⟨a,b,x⟩ := apply_value p r s' ha.1 hb.1
  obtain ⟨c,d,y⟩ := apply_value p r s' ha.2.1 hb.2.1
  obtain ⟨i,j,z⟩ := apply_value p r s' ha.2.2 hb.2.2
  exact ⟨(a,c,i),(b,d,j),x,y,z⟩

theorem change_minor (p : Spine Q e f o) (comm : Abelian Q e f)
    (x' : apply_row Q e f R S a b i j) (y' : apply_row Q e f R S c d k l)
    (rs : minor Q e f R S t) (h : minor Q e f (a,b) (c,d) u) (tu : Times Q e f t u v) :
    minor Q e f (i,j) (k,l) v := by
  obtain ⟨_,_,ax,bx,xh⟩ := x'
  obtain ⟨_,_,cy,dy,yh⟩ := y'
  exact two_blocks p comm ax cy bx dy xh yh
    (by
      obtain ⟨_,_,ad,bc,w⟩ := h
      exact ⟨_,_,ad,comm bc,w⟩)
    rs (comm tu)

theorem change_oriented (p : Spine Q e f o) (comm : Abelian Q e f)
    (x' : apply_row Q e f R S a b i j) (y' : apply_row Q e f R S c d k l)
    (rs : minor Q e f R S t) (h : oriented Q e f s (a,b) (c,d) u) (tu : Times Q e f t u v) :
    oriented Q e f s (i,j) (k,l) v := by
  obtain ⟨_,m,g⟩ := h
  obtain ⟨_,ti⟩ := p.product (product_axes tu).1 (minor_axis p m)
  obtain ⟨_,st⟩ := p.product (product_axes g).1 (product_axes tu).1
  exact ⟨_,change_minor p comm x' y' rs m ti,hg_chain p st ti (p.associate (comm st) g tu)⟩

theorem change_wedge (p : Spine Q e f o) (comm : Abelian Q e f)
    (g : transform Q e f R S A B C F) (rs : minor Q e f R S t)
    (h : wedge Q e f s A B U) (tu : hg_scale Q e f t U V) : wedge Q e f s C F V :=
  ⟨change_minor p comm g.2.1 g.2.2 rs h.1 tu.1,
    change_oriented p comm g.2.2 g.1 rs h.2.1 tu.2.1,
    change_oriented p comm g.1 g.2.1 rs h.2.2 tu.2.2⟩

/-- Changing the input pair scales its pole by the adjoint of the
determinant. This holds even for singular coefficient matrices. -/
theorem input_covariance (p : Spine Q e f o) (comm : Abelian Q e f)
    (g : transform Q e f R S A B C F) (rs : minor Q e f R S t)
    (h : pole Q e f s A B U) (tx : Adjoint Q e f t x) (xu : hg_scale Q e f x U V) :
    pole Q e f s C F V := by
  obtain ⟨W',w,m'⟩ := h
  have rw : hg_vector Q e W' := ⟨m'.1.radial,m'.2.1.radial,m'.2.2.radial⟩
  obtain ⟨_,tw,_⟩ := hg_scale_exists p (minor_axis p rs) rw
  exact ⟨_,change_wedge p comm g rs w tw,tx.product p m'.1 tw.1 (comm xu.1),
    tx.product p m'.2.1 tw.2.1 (comm xu.2.1),tx.product p m'.2.2 tw.2.2 (comm xu.2.2)⟩

theorem changed_pole (p : Spine Q e f o) (comm : Abelian Q e f)
    (g : transform Q e f R S A B C F) (rs : minor Q e f R S t)
    (h : pole Q e f s A B U) (nt : ¬ Origin Q t) :
    ∃ V x, pole Q e f s C F V ∧ hg_scale Q e f x U V ∧ ¬ Origin Q x := by
  obtain ⟨_,tx⟩ := adjoint_exists p (minor_axis p rs)
  obtain ⟨_,xu,_⟩ := hg_scale_exists p tx.1 (pole_vector h)
  exact ⟨_,_,input_covariance p comm g rs h tx xu,xu,tx.live p nt⟩

/-- The two independent two-by-two changes need only nonzero determinants.
The equivalence transports the non-null domain as well as the readings. -/
theorem polarLineSpread_basis_change (p : Spine Q e f o) (comm : Abelian Q e f)
    {A' B' C' F' : X × X × X}
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C) (hf : hg_vector Q e F)
    (g : transform Q e f R S A B A' B') (rs : minor Q e f R S a) (na : ¬ Origin Q a)
    (h : transform Q e f L M C F C' F') (lm : minor Q e f L M b) (nb : ¬ Origin Q b) :
    polar Q e f o s A B C F q t ↔ polar Q e f o s A' B' C' F' q t := by
  obtain ⟨_,l,_⟩ := pole_value p s ha hb
  obtain ⟨_,r,_⟩ := pole_value p s hc hf
  obtain ⟨_,_,l',ul,nu⟩ := changed_pole p comm g rs l na
  obtain ⟨_,_,r',vr,nv⟩ := changed_pole p comm h lm r nb
  exact (polar_iff p l r).trans ((mg_rescaling p comm ul vr nu nv).trans (polar_iff p l' r').symm)

#print axioms oriented_adj
#print axioms wedge_adj
#print axioms mixed_oriented
#print axioms slot_times
#print axioms split_row
#print axioms cauchy_binet
#print axioms mixed_lagrange
#print axioms pole_norm
#print axioms polar
#print axioms eta
#print axioms polar_iff
#print axioms exterior_modulus_eq_pole_modulus
#print axioms polarLineSpread_formula
#print axioms line_domain
#print axioms apply_row
#print axioms transform
#print axioms apply_value
#print axioms change_value
#print axioms change_minor
#print axioms change_oriented
#print axioms change_wedge
#print axioms input_covariance
#print axioms changed_pole
#print axioms polarLineSpread_basis_change

end UnitExterior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
