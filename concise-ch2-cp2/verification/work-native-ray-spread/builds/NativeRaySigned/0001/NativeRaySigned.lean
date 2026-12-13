import NativeRayConstruct
import NativeRayDifference

/-! Encode each signed value as a displacement between two diagonal readings. All input and output operations here use incidence alone. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n : X}

def SideGap (Q : X → X → Prop) (e a b x : X) :=
  ∃ u v, Projective.pairing Q e u u a ∧ Projective.pairing Q e v v b ∧
    Radial Q e x ∧ IntrinsicSum Q a x b

def SideAdd (Q : X → X → Prop) (e x y z : X) :=
  ∃ a b c d u v, SideGap Q e a b x ∧ SideGap Q e c d y ∧
    PerpendicularSum Q e a c u ∧ PerpendicularSum Q e b d v ∧ SideGap Q e u v z

def SideMul (Q : X → X → Prop) (e x y z : X) :=
  ∃ a b c d r s t w u v, SideGap Q e a b x ∧ SideGap Q e c d y ∧
    ScaledProduct Q e a d r ∧ ScaledProduct Q e b c s ∧ ScaledProduct Q e a c t ∧
    ScaledProduct Q e b d w ∧ PerpendicularSum Q e r s u ∧ PerpendicularSum Q e t w v ∧
    SideGap Q e u v z

variable (p : Spine Q e f o) (anc : Anchor Q e)
include p anc

theorem side_gap (a b x : X) :
    SideGap Q e a b x ↔ SquareValue Q e f a ∧ SquareValue Q e f b ∧ Plus Q e f a x b := by
  constructor
  · rintro ⟨_,_,aa,bb,rx,sum⟩
    exact ⟨diagonal_square p anc aa,diagonal_square p anc bb,
      (p.incidence.projective_plus p.moves _ _ _).mp ⟨aa.1,rx,bb.1,sum⟩⟩
  rintro ⟨sa,sb,g⟩
  obtain ⟨_,aa,_⟩ := perpendicular_square p anc e sa
  obtain ⟨_,bb,_⟩ := perpendicular_square p anc e sb
  obtain ⟨_,rx,_,sum⟩ := (p.incidence.projective_plus p.moves _ _ _).mpr g
  exact ⟨_,_,aa,bb,rx,sum⟩

theorem side_fixed (g : SideGap Q e a b x) : Adjoint Q e f x x := by
  obtain ⟨sa,sb,h⟩ := (side_gap p anc _ _ _).mp g
  exact norm_fixed_gap p (norm_square_fixed p sa) (norm_square_fixed p sb) h

theorem side_present (x : X) : (∃ a b, SideGap Q e a b x) ↔ Adjoint Q e f x x := by
  refine ⟨fun ⟨_,_,h⟩ => side_fixed p anc h,?_⟩
  intro hx
  obtain ⟨_,_,h⟩ := norm_difference p hx
  exact ⟨_,_,(side_gap p anc _ _ _).mpr h⟩

theorem side_build_sum (sa : SquareValue Q e f a) (sb : SquareValue Q e f b) :
    ∃ q, PerpendicularSum Q e a b q ∧ SquareValue Q e f q ∧ Plus Q e f a b q := by
  obtain ⟨_,h⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (norm_square_fixed p sa).1 (norm_square_fixed p sb).1
  exact ⟨_,(perpendicular_sum p anc _ _ _).mpr ⟨sa,sb,h⟩,square_sum p anc sa sb h,h⟩

theorem side_build_product (c : Abelian Q e f) (sa : SquareValue Q e f a)
    (sb : SquareValue Q e f b) :
    ∃ q, ScaledProduct Q e a b q ∧ SquareValue Q e f q ∧ Times Q e f a b q := by
  obtain ⟨_,h⟩ := p.product (norm_square_fixed p sa).1 (norm_square_fixed p sb).1
  exact ⟨_,(scaled_product p anc c _ _ _).mpr ⟨sa,sb,h⟩,square_product p (unit_central c) sa sb h,h⟩

theorem side_add (x y z : X) :
    SideAdd Q e x y z ↔ Adjoint Q e f x x ∧ Adjoint Q e f y y ∧ Plus Q e f x y z := by
  have m := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨_,_,_,_,_,_,g,h,l,r,out⟩
    have hx := side_fixed p anc g
    have hy := side_fixed p anc h
    obtain ⟨_,sxy⟩ := m.sum_exists p.origin hx.1 hy.1
    have eq := ray_difference_add p ((side_gap p anc _ _ _).mp g).2.2
      ((side_gap p anc _ _ _).mp h).2.2 ((perpendicular_sum p anc _ _ _).mp l).2.2
      ((perpendicular_sum p anc _ _ _).mp r).2.2 sxy
    exact ⟨hx,hy,m.cancel p.origin eq ((side_gap p anc _ _ _).mp out).2.2 ▸ sxy⟩
  rintro ⟨hx,hy,xy⟩
  obtain ⟨_,_,g⟩ := (side_present p anc x).mpr hx
  obtain ⟨_,_,h⟩ := (side_present p anc y).mpr hy
  obtain ⟨sa,sb,ax⟩ := (side_gap p anc _ _ _).mp g
  obtain ⟨sc,sd,cy⟩ := (side_gap p anc _ _ _).mp h
  obtain ⟨_,l,su,ac⟩ := side_build_sum p anc sa sc
  obtain ⟨_,r,sv,bd⟩ := side_build_sum p anc sb sd
  exact ⟨_,_,_,_,_,_,g,h,l,r,(side_gap p anc _ _ _).mpr
    ⟨su,sv,ray_difference_add p ax cy ac bd xy⟩⟩

theorem side_mul (c : Abelian Q e f) (x y z : X) :
    SideMul Q e x y z ↔ Adjoint Q e f x x ∧ Adjoint Q e f y y ∧ Times Q e f x y z := by
  have m := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,g,h,r,s,t,w,l,j,out⟩
    have hx := side_fixed p anc g
    have hy := side_fixed p anc h
    obtain ⟨_,prod⟩ := p.product hx.1 hy.1
    have eq := ray_difference_mul p ((side_gap p anc _ _ _).mp g).2.2
      ((side_gap p anc _ _ _).mp h).2.2 ((scaled_product p anc c _ _ _).mp r).2.2
      ((scaled_product p anc c _ _ _).mp s).2.2 ((scaled_product p anc c _ _ _).mp t).2.2
      ((scaled_product p anc c _ _ _).mp w).2.2 ((perpendicular_sum p anc _ _ _).mp l).2.2
      ((perpendicular_sum p anc _ _ _).mp j).2.2 prod
    exact ⟨hx,hy,m.cancel p.origin eq ((side_gap p anc _ _ _).mp out).2.2 ▸ prod⟩
  rintro ⟨hx,hy,xy⟩
  obtain ⟨_,_,g⟩ := (side_present p anc x).mpr hx
  obtain ⟨_,_,h⟩ := (side_present p anc y).mpr hy
  obtain ⟨sa,sb,ax⟩ := (side_gap p anc _ _ _).mp g
  obtain ⟨sc,sd,cy⟩ := (side_gap p anc _ _ _).mp h
  obtain ⟨_,r,sr,ad⟩ := side_build_product p anc c sa sd
  obtain ⟨_,s,ss,bc⟩ := side_build_product p anc c sb sc
  obtain ⟨_,t,st,ac⟩ := side_build_product p anc c sa sc
  obtain ⟨_,w,sw,bd⟩ := side_build_product p anc c sb sd
  obtain ⟨_,l,su,neg⟩ := side_build_sum p anc sr ss
  obtain ⟨_,j,sv,pos⟩ := side_build_sum p anc st sw
  exact ⟨_,_,_,_,_,_,_,_,_,_,g,h,r,s,t,w,l,j,
    (side_gap p anc _ _ _).mpr ⟨su,sv,ray_difference_mul p ax cy ad bc ac bd neg pos xy⟩⟩

#print axioms SideGap
#print axioms SideAdd
#print axioms SideMul
#print axioms side_gap
#print axioms side_fixed
#print axioms side_present
#print axioms side_build_sum
#print axioms side_build_product
#print axioms side_add
#print axioms side_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
