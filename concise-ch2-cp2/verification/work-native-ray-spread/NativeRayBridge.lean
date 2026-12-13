import NativeRayValue
import NativeRayImage

/-! The spread and overlap range over complementary represented norms. Removing the perpendicular case gives exactly the compact readings from the origin. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n : X}

open PencilMoves (product_axis)
variable (p : Spine Q e f o) (anc : Anchor Q e) (c : Abelian Q e f)
include p anc c

omit anc in
theorem ray_quotient (ss : SquareValue Q e f s) (st : SquareValue Q e f t)
    (live : ¬ Origin Q t) :
    ∃ n, SquareValue Q e f n ∧ Times Q e f n t s := by
  obtain ⟨_,_,m,_⟩ := p.divide_right (norm_square_fixed p st).1 live (norm_square_fixed p ss).1
  exact ⟨_,square_remove p (unit_central c) st live (c m) ss,m⟩

theorem ray_interval (s t : X) :
    (∃ y, RayReading Q e e y s t) ↔
    SquareValue Q e f s ∧ SquareValue Q e f t ∧ Plus Q e f t s e := by
  refine ⟨fun ⟨_,h⟩ => ray_range p anc c h,?_⟩
  rintro ⟨ss,st,sum⟩
  rcases p.split (norm_square_fixed p st).1 with z|live
  · obtain rfl := p.pin z
    have he := (norm_equal p ((Seed.moves p.incidence p.moves).commute p.origin sum)).mpr p.origin
    subst s
    obtain ⟨y,yy,ey⟩ := perpendicular_square p anc e (unit_square p)
    have one : Radial Q e e := .inl rfl
    exact ⟨y,(ray_balance p (p.unit_pair one) yy ey (square_zero_flip p ey)
      (p.unit_left one) (p.times_zero_left ey.1)).mpr ⟨p.unit,p.times_zero_left one,sum⟩⟩
  obtain ⟨_,h,k⟩ := ray_quotient p c ss st live
  exact ray_from_norm p anc c h k sum

theorem ray_compact_iff (s t : X) :
    (∃ x, Projective.metric Q e true o x s t) ↔
    (¬ Origin Q t) ∧ ∃ y, RayReading Q e e y s t := by
  constructor
  · rintro ⟨x,g⟩
    obtain ⟨_,_,xx,_⟩ := pair_value p x x
    exact ⟨(compact_ratio p anc (unit_central c) xx g).2.1,ray_from_compact p anc c g⟩
  rintro ⟨live,h⟩
  obtain ⟨ss,st,sum⟩ := (ray_interval p anc c s t).mp h
  obtain ⟨_,sn,nt⟩ := ray_quotient p c ss st live
  obtain ⟨x,xx,_⟩ := perpendicular_square p anc e sn
  have j := Seed.moves p.incidence p.moves
  obtain ⟨u,add⟩ := j.sum_exists p.origin (a:=e) (.inl rfl) xx.1
  obtain ⟨_,prod⟩ := p.product add.1 (product_axes nt).2
  have eq := j.single p.origin (p.right_dist add (p.unit_left (product_axes nt).2) nt prod) sum
  have f0 : Projective.form Q e true x x u :=
    ⟨_,xx,(p.incidence.projective_plus p.moves _ _ _).mpr add⟩
  obtain ⟨_,g⟩ := (base_spread p anc f0).mpr (eq ▸ prod)
  have k := (norm_compact p anc c g).2.2
  exact ⟨x,j.cancel p.origin k sum ▸ g⟩

#print axioms ray_quotient
#print axioms ray_interval
#print axioms ray_compact_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
