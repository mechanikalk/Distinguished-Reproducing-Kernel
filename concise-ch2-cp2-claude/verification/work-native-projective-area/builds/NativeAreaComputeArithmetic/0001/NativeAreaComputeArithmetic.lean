import NativeAreaWedge

/-! Recover the scalar operations from three configurations of the two columns of an area test. The negative unit is detected by contact with the unit. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate Pairing AddPoint)
open PencilMoves (zero_axis product_axis gram_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l h q n : X}
variable (p : ReciprocalPanel Q e f i)
include p

def AreaProduct (Q : X → X → Prop) (e f x y z : X) :=
  ∃ o u v, Origin Q o ∧ Grid Q e f x o u ∧ Grid Q e f o y v ∧ Area Q e f u v z

def AreaSum (Q : X → X → Prop) (e f x y z : X) :=
  ∃ n u v, Q n e ∧ Grid Q e f x y u ∧ Grid Q e f n e v ∧ Area Q e f u v z

def AreaDifference (Q : X → X → Prop) (e f x y z : X) :=
  ∃ u v, Grid Q e f x y u ∧ Grid Q e f e e v ∧ Area Q e f u v z

theorem area_by_columns (gu : Grid Q e f a b u) (gv : Grid Q e f c d v)
    (left : Times Q e f a d r) (right : Times Q e f b c s) (z : X) :
    Area Q e f u v z ↔ Difference Q e f r s z := by
  obtain ⟨_,m,g,pr⟩ := p.toPanel
  refine ⟨?_,fun sub => ⟨_,_,_,_,_,_,gu,gv,left,right,sub⟩⟩
  rintro ⟨_,_,_,_,_,_,hu,hv,l,k,sub⟩
  obtain ⟨rfl,rfl⟩ := m.point_labels g gu hu
  obtain ⟨rfl,rfl⟩ := m.point_labels g gv hv
  obtain rfl := (m.full_rays g pr).single left l
  obtain rfl := (m.full_rays g pr).single right k
  exact sub

theorem area_product_iff (x y z : X) : AreaProduct Q e f x y z ↔ Times Q e f x y z := by
  obtain ⟨_,m,g,pr⟩ := p.toPanel
  constructor
  · rintro ⟨_,_,_,ho,gu,gv,ar⟩
    obtain ⟨_,mul⟩ := m.product_exists g pr gu.1 gv.2.1
    have sub := (area_by_columns p gu gv mul (p.mul_zero gv.1 ho) z).mp ar
    exact m.cancel ho (m.commute ho (m.plus_zero (product_axis mul) ho)) sub ▸ mul
  · intro mul
    obtain ⟨_,ho⟩ := g.origin
    obtain ⟨rx,ry⟩ := wedge_axes mul
    obtain ⟨_,gu⟩ := m.make _ _ rx (zero_axis ho)
    obtain ⟨_,gv⟩ := m.make _ _ (zero_axis ho) ry
    exact ⟨_,_,_,ho,gu,gv,(area_by_columns p gu gv mul (p.mul_zero gv.1 ho) z).mpr
      (m.commute ho (m.plus_zero (product_axis mul) ho))⟩

theorem area_difference_iff (x y z : X) :
    AreaDifference Q e f x y z ↔ Difference Q e f x y z := by
  obtain ⟨_,m,g,_⟩ := p.toPanel
  constructor
  · rintro ⟨_,_,gu,gv,ar⟩
    exact (area_by_columns p gu gv (m.times_one g gu.1) (m.times_one g gu.2.1) z).mp ar
  · intro sub
    obtain ⟨_,ho⟩ := g.origin
    obtain ⟨_,gu⟩ := m.make _ _ sub.1 ((m.vertical ho).mpr sub).axes.1
    obtain ⟨_,gv⟩ := m.make e e (.inl rfl) (.inl rfl)
    exact ⟨_,_,gu,gv,(area_by_columns p gu gv (m.times_one g gu.1) (m.times_one g gu.2.1) z).mpr sub⟩

theorem area_sum_columns (gu : Grid Q e f x y u) (gv : Grid Q e f n e v)
    (hit : Q n e) (z : X) : Area Q e f u v z ↔ Plus Q e f x y z := by
  obtain ⟨hb,m,g,pr⟩ := p.toPanel
  obtain ⟨_,t,_,ho,neg⟩ := ((m.conj_unit g).2.2 n gv.1).mp hit
  obtain rfl := (m.full_rays g pr).single (m.times_one g gv.1) t
  obtain ⟨_,yn⟩ := m.product_exists g pr gu.2.1 gv.1
  have opp := m.left_dist g pr hb neg (m.times_one g gu.2.1) yn (p.mul_zero gu.2.1 ho)
  apply (area_by_columns p gu gv (m.times_one g gu.1) yn z).trans
  constructor
  · intro sub
    have rz := ((m.vertical ho).mpr sub).axes.2.1
    exact Gap.ungroup p (m.commute ho sub) (m.commute ho opp) (m.plus_zero rz ho)
  · intro sum
    exact m.commute ho (Gap.ungroup p sum opp (m.plus_zero gu.1 ho))

theorem area_sum_iff (x y z : X) : AreaSum Q e f x y z ↔ Plus Q e f x y z := by
  obtain ⟨_,m,g,_⟩ := p.toPanel
  constructor
  · rintro ⟨_,_,_,hit,gu,gv,ar⟩
    exact (area_sum_columns p gu gv hit z).mp ar
  · intro sum
    obtain ⟨_,ho⟩ := g.origin
    obtain ⟨n,neg⟩ := m.solve ho (.inl rfl) (zero_axis ho)
    have rn := ((m.vertical ho).mpr neg).axes.2.1
    have hit := ((m.conj_unit g).2.2 n rn).mpr ⟨_,m.times_one g rn,_,ho,neg⟩
    have rs := ((m.vertical ho).mpr sum).axes
    obtain ⟨_,gu⟩ := m.make _ _ rs.1 rs.2.1
    obtain ⟨_,gv⟩ := m.make _ e rn (.inl rfl)
    exact ⟨_,_,_,hit,gu,gv,(area_sum_columns p gu gv hit z).mpr sum⟩

#print axioms AreaProduct
#print axioms AreaSum
#print axioms AreaDifference
#print axioms area_by_columns
#print axioms area_product_iff
#print axioms area_difference_iff
#print axioms area_sum_columns
#print axioms area_sum_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
