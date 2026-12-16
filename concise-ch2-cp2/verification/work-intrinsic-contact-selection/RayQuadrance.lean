import RayScalar

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}

/-- The side from a vector to its quarter-turn has twice the original
    diagonal. The skew identity cancels both cross terms. -/
theorem turn_quadrance (r : ReturnsAt K e f o)
    (turn : Cycle.Plane (Links K) e f o x y)
    (xx : Projective.pairing (Links K) e x x a)
    (aa : Plus (Links K) e f a a b) : SideQuadrance (Links K) e x y b := by
  have p := r.spine
  obtain ⟨w,yw⟩ := plane_total p y
  have yy := (plane_pair p turn turn a).mp xx
  have ww := (plane_pair p yw yw a).mp yy
  obtain ⟨_,_,left,_⟩ := pair_value p w y
  obtain ⟨_,_,right,_⟩ := pair_value p y w
  have zero := plane_skew p yw yw left right
  have neg := (half_iff p x w).mp ((plane_square p x w).mp ⟨y,turn,yw⟩)
  obtain ⟨d,gap⟩ := gap_displace p y x
  have wd := ray_triangle p neg gap ((sum_laws p).reversible.zero p.origin y).1
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,l⟩ := ops.sum_exists p.origin xx.1 left.1
  obtain ⟨_,k⟩ := ops.sum_exists p.origin xx.1 right.1
  have total := p.plus_medial l k aa zero (ops.plus_zero aa.1 p.origin)
  exact ⟨d,gap,add_first p wd (add_second p wd ww left l)
    (add_second p wd right yy (ops.commute p.origin k)) total⟩

#print axioms turn_quadrance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
