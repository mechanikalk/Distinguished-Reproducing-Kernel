import NativeRayBase

/-! The displacement along two consecutive sides agrees with the direct
    displacement. Reversing a side realizes the intrinsic half turn. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z u v w : X}

variable (p : Spine Q e f o)
include p

theorem ray_triangle (xy : IntrinsicSum Q x u y) (xz : IntrinsicSum Q x v z)
    (yz : IntrinsicSum Q y w z) : IntrinsicSum Q u w v := by
  have law := sum_laws p
  obtain ⟨a,uw⟩ := law.reversible.total u w
  obtain ⟨_,xa⟩ := law.reversible.total x a
  have row := law.cancel xz xa (law.assoc xy uw yz xa)
  exact (law.read law.reversible.toProbeSum).mpr ⟨a,uw,fun k => (row k).symm⟩

theorem ray_reverse_turn (xy : IntrinsicSum Q x u y) (yx : IntrinsicSum Q y v x) :
    HalfTurn Q u v :=
  (half_iff p u v).mpr (ray_triangle p xy ((sum_laws p).reversible.zero p.origin x).2 yx)

theorem ray_reverse (xy : IntrinsicSum Q x u y) (yx : IntrinsicSum Q y v x) : Aligned Q u v := by
  have zero := (half_iff p o o).mpr ((sum_laws p).reversible.zero p.origin o).1
  exact (total_aligned p (half_turn p).1 zero (ray_reverse_turn p xy yx) u).mp
    ⟨u,.inl rfl,fun _ => Iff.rfl⟩

theorem ray_reverse_radial (xy : IntrinsicSum Q x u y) (yx : IntrinsicSum Q y v x) :
    Radial Q u v := by
  obtain ⟨_,rfl|apart,row⟩ := ray_reverse p xy yx
  · obtain rfl := half_fixed p (ray_reverse_turn p xy yx) row
    exact .inr fun ⟨_,hit,_⟩ => p.origin _ hit
  exact .inr fun ⟨_,hit,h⟩ => apart ⟨_,hit,(row _).mpr h⟩

#print axioms ray_triangle
#print axioms ray_reverse_turn
#print axioms ray_reverse
#print axioms ray_reverse_radial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
