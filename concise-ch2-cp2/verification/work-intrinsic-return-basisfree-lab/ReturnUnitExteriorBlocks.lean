import ReturnUnitExteriorMinor

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

#print axioms regroup
#print axioms mixed
#print axioms mixed_reverse
#print axioms mixed_sum
#print axioms minor_combine
#print axioms minor_reverse
#print axioms minor_rank_one
#print axioms mixed_product
#print axioms two_blocks

end UnitExterior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
