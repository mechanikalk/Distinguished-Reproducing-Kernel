import NativeRechartMoves

/-! Balance a shift and a scale by left multiplication, keeping the order of factors. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem scalar_balance (p : Spine Q e f o) (hk : Times Q e f a b c)
    (hc : Plus Q e f e c a) (na : ¬ Origin Q a)
    (ru : Radial Q e u) (bz : Times Q e f b z v) :
    Plus Q e f u v z ↔ Times Q e f a u z := by
  have m := Seed.moves p.incidence p.moves
  have ra := (product_axes hk).1
  have rz := (product_axes bz).2
  obtain ⟨_,av⟩ := p.product ra (product_axis bz)
  obtain ⟨_,az⟩ := p.product ra rz
  have sum := p.right_dist hc (p.unit_left rz) (p.associate hk bz av) az
  constructor
  · intro g
    obtain ⟨_,au⟩ := p.product ra ru
    exact m.cancel p.origin (m.commute p.origin (p.left_dist g au av az))
      (m.commute p.origin sum) ▸ au
  intro au
  obtain ⟨_,g⟩ := m.sum_exists p.origin ru (product_axis bz)
  obtain ⟨_,aw⟩ := p.product ra g.1
  obtain rfl := p.incidence.single p.moves (p.left_dist g au av aw) sum
  exact cancel_factor p.incidence.rays na aw az ▸ g

theorem scale_balance (p : Spine Q e f o) (hk : Times Q e f a b c)
    (hc : Plus Q e f e c a) (na : ¬ Origin Q a) (u z : X) :
    (∃ v, PointScale Q e o b z v ∧ PointShift Q o u v z) ↔ ProjectiveScale Q e a u z := by
  obtain ⟨_,_,gu⟩ := p.cover u
  constructor
  · rintro ⟨v,sc,add⟩
    obtain ⟨_,_,gz⟩ := p.cover z
    obtain ⟨_,_,l,r,gv⟩ := scaled_axes p gz ((point_scale p _ _ _).mp sc)
    obtain ⟨_,probe,g⟩ := (point_shift p _ _ _).mp add
    obtain ⟨s,t⟩ := p.incidence.sum_coords p.moves probe gu gv gz g
    exact (p.incidence.projective_scale p.moves _ _ _).mpr
      ⟨(product_axes hk).1,_,_,_,_,gu,(scalar_balance p hk hc na gu.1 l).mp s,
        (scalar_balance p hk hc na gu.2.1 r).mp t,gz⟩
  intro h
  obtain ⟨_,_,s,t,gz⟩ := scaled_axes p gu h
  obtain ⟨v,sc⟩ := scale_full p (product_axes hk).2 z
  obtain ⟨_,_,l,r,gv⟩ := scaled_axes p gz sc
  exact ⟨v,(point_scale p _ _ _).mpr sc,(point_shift p _ _ _).mpr
    ((p.incidence.intrinsic_sum p.moves _ _ _).mp
      ⟨_,_,_,_,_,_,gu,gv,(scalar_balance p hk hc na gu.1 l).mpr s,
        (scalar_balance p hk hc na gu.2.1 r).mpr t,gz⟩)⟩

#print axioms scalar_balance
#print axioms scale_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
