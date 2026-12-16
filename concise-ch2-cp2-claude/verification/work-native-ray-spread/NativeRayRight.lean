import NativeRayVertex
import NativeRayShift
import NativeRaySide

/-! Reversing a side preserves its quadrance. At unit spread, the reversed
    first side remains perpendicular to the second, so their quadrances add. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z t a b d : X}
variable (p : Spine Q e f o)
include p

theorem side_reverse : SideQuadrance Q e x y a ↔ SideQuadrance Q e y x a := by
  obtain ⟨_,xy⟩ := gap_displace p y x
  obtain ⟨_,yx⟩ := gap_displace p x y
  have neg := (half_iff p _ _).mp (ray_reverse_turn p xy yx)
  exact (side_read p xy).trans ((negate_pairing p neg neg a).trans (side_read p yx).symm)

theorem vertex_pythagoras (r : VertexReading Q e x y z e t)
    (aQ : SideQuadrance Q e x y a) (bQ : SideQuadrance Q e x z b)
    (dQ : SideQuadrance Q e y z d) : Plus Q e f a b d := by
  obtain ⟨u,v,xy,xz,g⟩ := r
  obtain ⟨w,yx,ww⟩ := (side_reverse p).mp aQ
  obtain ⟨_,yz,dd⟩ := dQ
  have vv := (side_read p xz).mp bQ
  have uv := silent_pair p ((ray_perpendicular p g).2.mp rfl)
  obtain ⟨_,_,wv,_⟩ := pair_value p w v
  have zero := (norm_equal p (turn_pair p (ray_reverse_turn p xy yx) uv wv)).mp rfl
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ww.1 vv.1
  have diag := projection_pythagoras p (ray_triangle p yx yz xz) ww vv (p.pin zero ▸ wv) sum
  exact pair_unique p diag dd ▸ sum

#print axioms side_reverse
#print axioms vertex_pythagoras
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
