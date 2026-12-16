import ReturnUnitGeometry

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


/-- The oriented two-by-two determinant. The defining equation is
the sum of the off-diagonal product and the value equals the diagonal product. -/
def minor (Q : X → X → Prop) (e f : X) (L M : X × X) (u : X) :=
  ∃ x y, Times Q e f L.1 M.2 x ∧ Times Q e f L.2 M.1 y ∧ Plus Q e f y u x

def row (Q : X → X → Prop) (e : X) (L : X × X) := Radial Q e L.1 ∧ Radial Q e L.2

def scale (Q : X → X → Prop) (e f a : X) (L M : X × X) :=
  Times Q e f a L.1 M.1 ∧ Times Q e f a L.2 M.2

def combine (Q : X → X → Prop) (e f : X) (s : mg_side Q e f) (L M N : X × X) :=
  mg_sign Q e f s L.1 M.1 N.1 ∧ mg_sign Q e f s L.2 M.2 N.2

theorem minor_value (p : Spine Q e f o) (l : row Q e L) (m' : row Q e M) :
    ∃ u, Radial Q e u ∧ minor Q e f L M u := by
  obtain ⟨_,x⟩ := p.product l.1 m'.2
  obtain ⟨_,y⟩ := p.product l.2 m'.1
  obtain ⟨_,h⟩ := (Seed.moves p.incidence p.moves).solve p.origin (product_axis y) (product_axis x)
  have r := ((p.incidence.projective_plus p.moves _ _ _).mpr h).2.1
  exact ⟨_,r,_,_,x,y,h⟩

theorem minor_axis (p : Spine Q e f o) (h : minor Q e f L M u) : Radial Q e u := by
  obtain ⟨_,_,_,_,t⟩ := h
  exact ((p.incidence.projective_plus p.moves _ _ _).mpr t).2.1

theorem minor_single (p : Spine Q e f o)
    (l : minor Q e f L M u) (r : minor Q e f L M v) : u=v := by
  obtain ⟨_,_,a,b,c⟩ := l
  obtain ⟨_,_,d,h,i⟩ := r
  obtain rfl := p.incidence.rays.single a d
  obtain rfl := p.incidence.rays.single b h
  exact (Seed.moves p.incidence p.moves).cancel p.origin c i

theorem minor_zero (p : Spine Q e f o) (comm : Abelian Q e f) (l : row Q e L) :
    minor Q e f L L o := by
  obtain ⟨_,x⟩ := p.product l.1 l.2
  exact ⟨_,_,x,comm x,(Seed.moves p.incidence p.moves).plus_zero (product_axis x) p.origin⟩

theorem difference_adj (p : Spine Q e f o) (ac : Adjoint Q e f a c) (bd : Adjoint Q e f b d)
    (l : Plus Q e f b u a) (r : Plus Q e f d v c) : Adjoint Q e f u v := by
  obtain ⟨_,s,_,neg,_⟩ := mg_sides_spine p
  exact mg_sign_adj p ac bd ((mg_neg p neg).mpr l) ((mg_neg p neg).mpr r)

theorem minor_adj (p : Spine Q e f o) (comm : Abelian Q e f)
    (a : Adjoint Q e f L.1 R.1) (b : Adjoint Q e f L.2 R.2)
    (c : Adjoint Q e f M.1 S.1) (d : Adjoint Q e f M.2 S.2)
    (x : minor Q e f L M u) (y : minor Q e f R S v) : Adjoint Q e f u v := by
  obtain ⟨_,_,i,j,h⟩ := x
  obtain ⟨_,_,k,l,r⟩ := y
  exact difference_adj p (a.product p d i (comm k)) (b.product p c j (comm l)) h r

theorem minor_scale (p : Spine Q e f o) (comm : Abelian Q e f)
    (l : scale Q e f a L R) (m' : scale Q e f b M S)
    (h : minor Q e f L M u) (ab : Times Q e f a b c) (cu : Times Q e f c u v) :
    minor Q e f R S v := by
  obtain ⟨_,_,i,j,w⟩ := h
  obtain ⟨_,x⟩ := p.product (product_axis ab) (product_axis i)
  obtain ⟨_,y⟩ := p.product (product_axis ab) (product_axis j)
  exact ⟨_,_,product_rectangle p comm l.1 m'.2 ab i x,
    product_rectangle p comm l.2 m'.1 ab j y,p.left_dist w y cu x⟩

theorem scaled (h : scale Q e f a L R) : row Q e R :=
  ⟨product_axis h.1,product_axis h.2⟩

theorem sign_axis (h : mg_sign Q e f s a b c) : Radial Q e c := by
  obtain ⟨_,_,sum⟩ := h
  exact sum.1

theorem combined (h : combine Q e f s L M N) : row Q e N :=
  ⟨sign_axis h.1,sign_axis h.2⟩

/-- Addition of rows with no choice of orientation. -/
def row_sum (Q : X → X → Prop) (e f : X) (L M N : X × X) :=
  Plus Q e f L.1 M.1 N.1 ∧ Plus Q e f L.2 M.2 N.2

theorem combine_sum (p : Spine Q e f o) (pos : s.val = e) (h : row_sum Q e f L M N) :
    combine Q e f s L M N := ⟨(mg_pos p pos).mpr h.1,(mg_pos p pos).mpr h.2⟩

theorem sign_sum (p : Spine Q e f o)
    (ij : mg_sign Q e f s i j k) (ab : mg_sign Q e f s a b c)
    (ia : Plus Q e f i a x) (jb : Plus Q e f j b y)
    (xy : mg_sign Q e f s x y z) : Plus Q e f k c z := by
  obtain ⟨_,h⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (sign_axis ij) (sign_axis ab)
  exact mg_sign_unique p (mg_sign_add p ij ab ia jb h) xy ▸ h

theorem minor_left (p : Spine Q e f o) (comm : Abelian Q e f)
    (h : combine Q e f s L M N)
    (l : minor Q e f L R a) (r : minor Q e f M R b) (sum : mg_sign Q e f s a b c) :
    minor Q e f N R c := by
  obtain ⟨_,_,i,j,w⟩ := l
  obtain ⟨_,_,k,m',t⟩ := r
  have n := combined h
  obtain ⟨_,x⟩ := p.product n.1 (product_axes i).2
  obtain ⟨_,y⟩ := p.product n.2 (product_axes j).2
  have first := mg_sign_mul p h.1 (comm i) (comm k) (comm x)
  have second := mg_sign_mul p h.2 (comm j) (comm m') (comm y)
  exact ⟨_,_,x,y,sign_sum p second sum w t first⟩

theorem minor_right (p : Spine Q e f o) (h : combine Q e f s L M N)
    (l : minor Q e f R L a) (r : minor Q e f R M b) (sum : mg_sign Q e f s a b c) :
    minor Q e f R N c := by
  obtain ⟨_,_,i,j,w⟩ := l
  obtain ⟨_,_,k,m',t⟩ := r
  have n := combined h
  obtain ⟨_,x⟩ := p.product (product_axes i).1 n.2
  obtain ⟨_,y⟩ := p.product (product_axes j).1 n.1
  have first := mg_sign_mul p h.1 j m' y
  have second := mg_sign_mul p h.2 i k x
  exact ⟨_,_,x,y,sign_sum p first sum w t second⟩

theorem regroup (p : Spine Q e f o)
    (ab : mg_sign Q e f s a b x) (cd : mg_sign Q e f s c d y)
    (xy : mg_sign Q e f s x y z) (ad : Plus Q e f a d u) (bc : Plus Q e f b c v) :
    mg_sign Q e f s u v z := by
  have ops := Seed.moves p.incidence p.moves
  have rz := sign_axis xy
  rcases mg_cases p s with pos|neg
  · exact (mg_pos p pos).mpr (p.plus_medial ad bc ((mg_pos p pos).mp ab)
      (ops.commute p.origin ((mg_pos p pos).mp cd)) ((mg_pos p pos).mp xy))
  · have ab := (mg_neg p neg).mp ab
    have cd := (mg_neg p neg).mp cd
    have xy := (mg_neg p neg).mp xy
    obtain ⟨_,xd⟩ := ops.sum_exists p.origin xy.1 ((p.incidence.projective_plus p.moves _ _ _).mpr ad).2.1
    obtain ⟨_,cz⟩ := ops.sum_exists p.origin cd.1 rz
    obtain rfl := p.plus_assoc cd xy cz (ops.commute p.origin xd)
    obtain ⟨_,vz⟩ := ops.sum_exists p.origin bc.1 rz
    exact (mg_neg p neg).mpr (p.plus_assoc bc cz vz (add_chain p ab xd ad) ▸ vz)

/-- The mixed term when two rows are changed simultaneously. -/
def mixed (Q : X → X → Prop) (e f : X) (L R M S : X × X) (v : X) :=
  ∃ b c, minor Q e f L S b ∧ minor Q e f M R c ∧ Plus Q e f b c v

theorem mixed_reverse (p : Spine Q e f o)
    (h : mixed Q e f L R M S v) : mixed Q e f M S L R v := by
  obtain ⟨_,_,x,y,h'⟩ := h
  exact ⟨_,_,y,x,(Seed.moves p.incidence p.moves).commute p.origin h'⟩

theorem mixed_sum (p : Spine Q e f o) (comm : Abelian Q e f)
    (l : mixed Q e f L R M S a) (r : mixed Q e f L R N T b)
    (mn : row_sum Q e f M N H) (st : row_sum Q e f S T J)
    (h : Plus Q e f a b c) : mixed Q e f L R H J c := by
  obtain ⟨_,_,x,y,xy⟩ := l
  obtain ⟨_,_,u',v',uv⟩ := r
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,xu⟩ := ops.sum_exists p.origin (minor_axis p x) (minor_axis p u')
  obtain ⟨_,yv⟩ := ops.sum_exists p.origin (minor_axis p y) (minor_axis p v')
  obtain ⟨_,_,pos,_⟩ := mg_sides_spine p
  exact ⟨_,_,minor_right p (combine_sum p pos st) x u' ((mg_pos p pos).mpr xu),
    minor_left p comm (combine_sum p pos mn) y v' ((mg_pos p pos).mpr yv),p.plus_medial xu yv xy uv h⟩

theorem minor_combine (p : Spine Q e f o) (comm : Abelian Q e f)
    (lm : combine Q e f s L M N) (rs : combine Q e f s R S T)
    (l : minor Q e f L R a) (r : minor Q e f M S d) (mix : mixed Q e f L R M S v)
    (ad : Plus Q e f a d u) (uv : mg_sign Q e f s u v z) : minor Q e f N T z := by
  obtain ⟨_,_,b',c',bc⟩ := mix
  obtain ⟨_,rx,ab⟩ := mg_sign_value p s (minor_axis p l) (minor_axis p b')
  obtain ⟨_,ry,cd⟩ := mg_sign_value p s (minor_axis p c') (minor_axis p r)
  obtain ⟨_,_,xy⟩ := mg_sign_value p s rx ry
  have eq := mg_sign_unique p (regroup p ab cd xy ad bc) uv
  exact eq ▸ minor_left p comm lm (minor_right p rs l b' ab) (minor_right p rs c' r cd) xy

theorem minor_reverse (p : Spine Q e f o) (comm : Abelian Q e f)
    (l : minor Q e f L M u) (r : minor Q e f M L v) : Plus Q e f u v o := by
  obtain ⟨_,_,a',b',h⟩ := l
  obtain ⟨_,_,c',d',g⟩ := r
  obtain rfl := p.incidence.rays.single (comm a') d'
  obtain rfl := p.incidence.rays.single (comm b') c'
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,w⟩ := ops.sum_exists p.origin ((p.incidence.projective_plus p.moves _ _ _).mpr h).2.1
    ((p.incidence.projective_plus p.moves _ _ _).mpr g).2.1
  exact ops.cancel p.origin (add_chain p h w g) (ops.plus_zero g.1 p.origin) ▸ w

theorem minor_rank_one (p : Spine Q e f o) (comm : Abelian Q e f)
    (l : scale Q e f a H L) (r : scale Q e f b H R) : minor Q e f L R o := by
  obtain ⟨_,ab⟩ := p.product (product_axes l.1).1 (product_axes r.1).1
  exact minor_scale p comm l r (minor_zero p comm ⟨(product_axes l.1).2,(product_axes l.2).2⟩)
    ab (p.times_zero_right (product_axis ab))

/-- Two rank-one summands contribute the product of the alternating minors.
No invertibility, independence or non-null hypotheses are required. -/
theorem mixed_product (p : Spine Q e f o) (comm : Abelian Q e f)
    (ah : scale Q e f a H L) (bh : scale Q e f b H R)
    (cj : scale Q e f c J M) (dj : scale Q e f d J S)
    (abcd : minor Q e f (a,b) (c,d) x) (hj : minor Q e f H J y)
    (xy : Times Q e f x y z) : mixed Q e f L R M S z := by
  obtain ⟨_,_,ad,bc,h⟩ := abcd
  obtain ⟨_,rw,jh⟩ := minor_value p
    (L:=J) (M:=H) ⟨(product_axes cj.1).2,(product_axes cj.2).2⟩
    ⟨(product_axes ah.1).2,(product_axes ah.2).2⟩
  obtain ⟨_,ady⟩ := p.product (product_axis ad) (product_axes xy).2
  obtain ⟨_,bcy⟩ := p.product (product_axis bc) (product_axes xy).2
  obtain ⟨_,bcw⟩ := p.product (product_axis bc) rw
  have cancel := p.left_dist (minor_reverse p comm hj jh) bcy bcw (p.times_zero_right (product_axis bc))
  have ops := Seed.moves p.incidence p.moves
  exact ⟨_,_,minor_scale p comm ah dj hj ad ady,minor_scale p comm cj bh jh (comm bc) bcw,
    p.plus_medial (p.right_dist h bcy xy ady) (ops.plus_zero (product_axis bcw) p.origin)
      cancel (ops.plus_zero (product_axis xy) p.origin)
      (ops.commute p.origin (ops.plus_zero (product_axis xy) p.origin))⟩

theorem two_blocks (p : Spine Q e f o) (comm : Abelian Q e f)
    (ah : scale Q e f a H L) (bh : scale Q e f b H R)
    (cj : scale Q e f c J M) (dj : scale Q e f d J S)
    (lm : row_sum Q e f L M N) (rs : row_sum Q e f R S T)
    (abcd : minor Q e f (a,b) (c,d) x) (hj : minor Q e f H J y)
    (xy : Times Q e f x y z) : minor Q e f N T z := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,_,pos,_⟩ := mg_sides_spine p
  exact minor_combine p comm (combine_sum p pos lm) (combine_sum p pos rs) (minor_rank_one p comm ah bh)
    (minor_rank_one p comm cj dj) (mixed_product p comm ah bh cj dj abcd hj xy)
    (ops.plus_zero (zero_axis p.origin) p.origin)
    ((mg_pos p pos).mpr (ops.commute p.origin (ops.plus_zero (product_axis xy) p.origin)))

/-- Multiply the determinant by the recovered square root of the unit. -/
def oriented (Q : X → X → Prop) (e f : X) (s : mg_side Q e f) (L M : X × X) (u : X) :=
  ∃ t, minor Q e f L M t ∧ Times Q e f s.val t u

/-- The signed alternating product. Both non-leading coordinates change
orientation on the indefinite side. -/
def wedge (Q : X → X → Prop) (e f : X) (s : mg_side Q e f) (A B U : X × X × X) :=
  minor Q e f (A.2.1,B.2.1) (A.2.2,B.2.2) U.1 ∧
  oriented Q e f s (A.2.2,B.2.2) (A.1,B.1) U.2.1 ∧
  oriented Q e f s (A.1,B.1) (A.2.1,B.2.1) U.2.2

/-- Signed cross-pole, using the conjugate of the signed minors. -/
def pole (Q : X → X → Prop) (e f : X) (s : mg_side Q e f) (A B U : X × X × X) :=
  ∃ V, wedge Q e f s A B V ∧ hg_star Q e f V U

/-- The exterior Hermitian pairing is the determinant of four independently
evaluated homogeneous pairings. Its definition does not use poles. -/
def pairing (Q : X → X → Prop) (e f : X) (s : mg_side Q e f) (A B C F : X × X × X) (u : X) :=
  ∃ i j k l, mg_form Q e f s A C i ∧ mg_form Q e f s A F j ∧
    mg_form Q e f s B C k ∧ mg_form Q e f s B F l ∧ minor Q e f (i,j) (k,l) u

theorem oriented_value (p : Spine Q e f o) (s : mg_side Q e f) (l : row Q e L) (r : row Q e M) :
    ∃ u, Radial Q e u ∧ oriented Q e f s L M u := by
  obtain ⟨_,rt,m⟩ := minor_value p l r
  obtain ⟨_,g⟩ := p.product (product_axes s.property).1 rt
  exact ⟨_,product_axis g,_,m,g⟩

theorem oriented_single (p : Spine Q e f o) (l : oriented Q e f s L M a)
    (r : oriented Q e f s L M b) : a=b := by
  obtain ⟨_,m,g⟩ := l
  obtain ⟨_,n,h⟩ := r
  obtain rfl := minor_single p m n
  exact p.incidence.rays.single g h

theorem oriented_pos (p : Spine Q e f o) (pos : s.val = e)
    (h : oriented Q e f s L M u) : minor Q e f L M u := by
  obtain ⟨t,m,g⟩ := h
  have eq := p.incidence.rays.single (p.unit_left (minor_axis p m))
    (Eq.mp (congrArg (fun z => Times Q e f z t u) pos) g)
  exact eq ▸ m

/-- The negative root reverses the rows. -/
theorem oriented_neg (p : Spine Q e f o) (comm : Abelian Q e f)
    (neg : Plus Q e f e s.val o) (h : oriented Q e f s L M u) : minor Q e f M L u := by
  obtain ⟨t,m,g⟩ := h
  have r := minor_axis p m
  have n := p.right_dist neg (p.unit_left r) g (p.times_zero_left r)
  obtain ⟨_,_,a,b,sum⟩ := m
  exact ⟨_,_,comm b,comm a,undo_sum p sum n⟩

theorem wedge_single (p : Spine Q e f o) (l : wedge Q e f s A B U) (r : wedge Q e f s A B V) :
    U=V := hg_eq (minor_single p l.1 r.1) (oriented_single p l.2.1 r.2.1)
      (oriented_single p l.2.2 r.2.2)

theorem wedge_value (p : Spine Q e f o) (s : mg_side Q e f) (ha : hg_vector Q e A) (hb : hg_vector Q e B) :
    ∃ U, hg_vector Q e U ∧ wedge Q e f s A B U := by
  have x : row Q e (A.1,B.1) := ⟨ha.1,hb.1⟩
  have y : row Q e (A.2.1,B.2.1) := ⟨ha.2.1,hb.2.1⟩
  have z : row Q e (A.2.2,B.2.2) := ⟨ha.2.2,hb.2.2⟩
  obtain ⟨a,ra,h⟩ := minor_value p y z
  obtain ⟨b,rb,i⟩ := oriented_value p s z x
  obtain ⟨c,rc,j⟩ := oriented_value p s x y
  exact ⟨(a,b,c),⟨ra,rb,rc⟩,h,i,j⟩

theorem pole_vector (h : pole Q e f s A B U) : hg_vector Q e U := by
  obtain ⟨_,_,g⟩ := h
  exact ⟨g.1.1,g.2.1.1,g.2.2.1⟩

theorem pole_unique (p : Spine Q e f o) (l : pole Q e f s A B U) (r : pole Q e f s A B V) :
    U=V := by
  obtain ⟨_,w,h⟩ := l
  obtain ⟨_,t,g⟩ := r
  obtain rfl := wedge_single p w t
  exact hg_eq (adjoint_unique p h.1 g.1) (adjoint_unique p h.2.1 g.2.1)
    (adjoint_unique p h.2.2 g.2.2)

theorem pole_value (p : Spine Q e f o) (s : mg_side Q e f) (ha : hg_vector Q e A) (hb : hg_vector Q e B) :
    ∃ U, pole Q e f s A B U ∧ ∀ V, pole Q e f s A B V → V=U := by
  obtain ⟨_,r,w⟩ := wedge_value p s ha hb
  obtain ⟨_,h,_⟩ := hg_star_exists p r
  exact ⟨_,⟨_,w,h⟩,fun _ l => pole_unique p l ⟨_,w,h⟩⟩

theorem pairing_value (p : Spine Q e f o) (s : mg_side Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C) (hf : hg_vector Q e F) :
    ∃ u, Radial Q e u ∧ pairing Q e f s A B C F u := by
  obtain ⟨i,ri,hi⟩ := mg_value p s ha hc
  obtain ⟨j,rj,hj⟩ := mg_value p s ha hf
  obtain ⟨k,rk,hk⟩ := mg_value p s hb hc
  obtain ⟨l,rl,hl⟩ := mg_value p s hb hf
  obtain ⟨_,r,m'⟩ := minor_value p (L:=(i,j)) (M:=(k,l)) ⟨ri,rj⟩ ⟨rk,rl⟩
  exact ⟨_,r,_,_,_,_,hi,hj,hk,hl,m'⟩

theorem pairing_unique (p : Spine Q e f o)
    (a : pairing Q e f s A B C F u) (b : pairing Q e f s A B C F v) : u=v := by
  obtain ⟨_,_,_,_,i,j,k,l,m'⟩ := a
  obtain ⟨_,_,_,_,i',j',k',l',n⟩ := b
  obtain rfl := mg_unique p i i'
  obtain rfl := mg_unique p j j'
  obtain rfl := mg_unique p k k'
  obtain rfl := mg_unique p l l'
  exact minor_single p m' n

theorem pairing_adj (p : Spine Q e f o) (comm : Abelian Q e f)
    (a : pairing Q e f s A B C F u) (b : pairing Q e f s C F A B v) : Adjoint Q e f u v := by
  obtain ⟨_,_,_,_,i,j,k,l,_,_,il,jk,h⟩ := a
  obtain ⟨_,_,_,_,i',j',k',l',_,_,il',jk',g⟩ := b
  exact difference_adj p ((mg_adj p i i').product p (mg_adj p l l') il (comm il'))
    ((mg_adj p j k').product p (mg_adj p k j') jk jk') h g

#print axioms minor
#print axioms row
#print axioms scale
#print axioms combine
#print axioms minor_value
#print axioms minor_axis
#print axioms minor_single
#print axioms minor_zero
#print axioms difference_adj
#print axioms minor_adj
#print axioms minor_scale
#print axioms scaled
#print axioms sign_axis
#print axioms combined
#print axioms row_sum
#print axioms combine_sum
#print axioms sign_sum
#print axioms minor_left
#print axioms minor_right
#print axioms regroup
#print axioms mixed
#print axioms mixed_reverse
#print axioms mixed_sum
#print axioms minor_combine
#print axioms minor_reverse
#print axioms minor_rank_one
#print axioms mixed_product
#print axioms two_blocks
#print axioms oriented
#print axioms wedge
#print axioms pole
#print axioms pairing
#print axioms oriented_value
#print axioms oriented_single
#print axioms oriented_pos
#print axioms oriented_neg
#print axioms wedge_single
#print axioms wedge_value
#print axioms pole_vector
#print axioms pole_unique
#print axioms pole_value
#print axioms pairing_value
#print axioms pairing_unique
#print axioms pairing_adj

end UnitExterior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
