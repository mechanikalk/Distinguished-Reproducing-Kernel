import NativeShearBase

/-! Reach an arbitrary pair by column operations. When the first horizontal coordinate vanishes, subtract the other column to obtain a pivot. -/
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

variable {d : X} (p : Spine Q e f o)
include p

theorem reach_column (gx : Grid Q e f a b x) : GeneratedPair Q e f x f a := by
  have s := generated_stable Q e f
  have m := Seed.moves p.incidence p.moves
  have scale := p.incidence.projective_scale p.moves
  have ea : ProjectiveScale Q e a e a :=
    (scale a e a).mpr ⟨gx.1,_,_,_,_,p.row_zero (.inl rfl),p.unit_right gx.1,
      p.times_zero_right gx.1,p.row_zero gx.1⟩
  obtain ⟨v,g,_⟩ := p.incidence.stands p.moves p.origin gx.2.1
  have bv := (scale b f v).mpr ⟨gx.2.1,_,_,_,_,p.incidence.mark p.origin,
    p.times_zero_right gx.2.1,p.unit_right gx.2.1,g⟩
  exact s.left (s.first s.seed ea ea) ⟨b,v,bv,(p.incidence.intrinsic_sum p.moves a v x).mp
    ⟨_,_,_,_,_,_,p.row_zero gx.1,g,m.plus_zero gx.1 p.origin,
      m.commute p.origin (m.plus_zero gx.2.1 p.origin),gx⟩⟩

theorem reach_multiple (gx : Grid Q e f a b x) (gy : Grid Q e f c d y)
    (ta : Times Q e f t a c) : ∃ z, GeneratedPair Q e f x y z := by
  have stable := generated_stable Q e f
  have m := Seed.moves p.incidence p.moves
  have scale := p.incidence.projective_scale p.moves
  have rt := (product_axes ta).1
  obtain ⟨u,tb⟩ := p.product rt gx.2.1
  obtain ⟨v,uv⟩ := m.solve p.origin (product_axis tb) gy.2.1
  have rv := ((p.incidence.projective_plus p.moves _ _ _).mpr uv).2.1
  obtain ⟨w,gw,_⟩ := p.incidence.stands p.moves p.origin rv
  have vw := (scale v f w).mpr ⟨rv,_,_,_,_,p.incidence.mark p.origin,
    p.times_zero_right rv,p.unit_right rv,gw⟩
  obtain ⟨z,va⟩ := p.product rv gx.1
  have vz := (scale v a z).mpr ⟨rv,_,_,_,_,p.row_zero gx.1,va,p.times_zero_right rv,
    p.row_zero (product_axis va)⟩
  obtain ⟨k,gk⟩ := p.incidence.make p.moves gy.1 (product_axis tb)
  have tk := (scale t x k).mpr ⟨rt,_,_,_,_,gx,ta,tb,gk⟩
  have step := (p.incidence.intrinsic_sum p.moves w k y).mp
    ⟨_,_,_,_,_,_,gw,gk,m.commute p.origin (m.plus_zero gy.1 p.origin),
      m.commute p.origin uv,gy⟩
  exact ⟨z,stable.right (stable.second (reach_column p gx) vw vz) ⟨t,k,tk,step⟩⟩

theorem reach_pivot (gx : Grid Q e f a b x) (na : ¬ Origin Q a) (y : X) :
    ∃ z, GeneratedPair Q e f x y z := by
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨_,_,ta,_⟩ := p.divide_right gx.1 na gy.1
  exact reach_multiple p gx gy ta

theorem generated_total (x y : X) : ∃ z, GeneratedPair Q e f x y z := by
  obtain ⟨a,b,gx⟩ := p.cover x
  rcases p.split gx.1 with ha|na
  · obtain rfl := p.pin ha
    obtain ⟨c,d,gy⟩ := p.cover y
    rcases p.split gy.1 with hc|nc
    · obtain rfl := p.pin hc
      exact reach_multiple p gx gy (p.unit_left gx.1)
    have m := Seed.moves p.incidence p.moves
    obtain ⟨u,cu⟩ := m.solve p.origin gy.1 gx.1
    obtain ⟨v,dv⟩ := m.solve p.origin gy.2.1 gx.2.1
    have nu : ¬ Origin Q u := fun h =>
      nc ((m.single p.origin cu (m.plus_zero gy.1 h)) ▸ p.origin)
    have add := p.incidence.projective_plus p.moves
    obtain ⟨w,gw⟩ := p.incidence.make p.moves ((add _ _ _).mpr cu).2.1 ((add _ _ _).mpr dv).2.1
    obtain ⟨z,g⟩ := reach_pivot p gw nu y
    have ey := (p.incidence.projective_scale p.moves e y y).mpr
      ⟨.inl rfl,_,_,_,_,gy,p.unit_left gy.1,p.unit_left gy.2.1,gy⟩
    exact ⟨z,(generated_stable Q e f).left g ⟨e,y,ey,(p.incidence.intrinsic_sum p.moves w y x).mp
      ⟨_,_,_,_,_,_,gw,gy,m.commute p.origin cu,m.commute p.origin dv,gx⟩⟩⟩
  exact reach_pivot p gx na y

#print axioms reach_column
#print axioms reach_multiple
#print axioms reach_pivot
#print axioms generated_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
