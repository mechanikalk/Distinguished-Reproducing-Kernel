import RayBuild
import RayScalar
import RayIncidence

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

open NativeIncidencePlane (Same)
open Release
variable {r₁ r₂ q s : X}


/-- No fixed nonzero point is requested. A disjoint pair of
    incidence rows in the compulsory motion suffices. -/
theorem ray_test (r : ReturnsAt K e f o) :
    (∃ x y, ¬ Origin (Links K) x ∧ Cycle.Plane (Links K) e f o x y ∧
      ¬ ∃ z, Links K x z ∧ Links K y z) ↔
    ∃ i j, OrthogonalOutputs K i j := by
  constructor
  · rintro ⟨x,y,nx,t,gap⟩
    obtain ⟨i,sc⟩ := (gap_iff r nx t).mp gap
    exact ⟨i,scalar_of_ray r nx t sc⟩
  rintro ⟨i,j,h⟩
  obtain ⟨x,y,nx,t,sc⟩ := ray_of_outputs r h
  exact ⟨x,y,nx,t,(gap_iff r nx t).mpr ⟨i,sc⟩⟩

theorem disjoint_iff_aligned (p : Spine Q e f o)
    (nx : ¬ Origin Q x) (turn : Cycle.Plane Q e f o x y) :
    (¬ ∃ z, Q x z ∧ Q y z) ↔ Aligned Q x y := by
  constructor
  · exact fun gap => ⟨y,.inr gap,fun _ => Iff.rfl⟩
  rintro ⟨u,eq|no,row⟩
  · exact (plane_separates p nx turn (eq.symm ▸ row)).elim
  exact fun ⟨z,xz,yz⟩ => no ⟨z,xz,(row z).mpr yz⟩

theorem disjoint_iff_silent (p : Spine Q e f o)
    (nx : ¬ Origin Q x) (turn : Cycle.Plane Q e f o x y) :
    (¬ ∃ z, Q x z ∧ Q y z) ↔
      ∃ k, ¬ Origin Q k ∧ Same Q k o x ∧ Same Q k o y := by
  constructor
  · intro gap
    obtain ⟨k,nk,h⟩ := p.perp x
    exact ⟨k,nk,h,p.on_ray nk nx h (.inr gap)⟩
  rintro ⟨k,nk,h,l⟩
  exact (disjoint_iff_aligned p nx turn).mpr (p.common_silent nk nx h l)

theorem disjoint_iff_spread (r : ReturnsAt K e f o)
    (nx : ¬ Origin (Links K) x) (turn : Cycle.Plane (Links K) e f o x y) :
    (¬ ∃ z, Links K x z ∧ Links K y z) ↔ RaySpread (Links K) e y x o := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  refine (disjoint_iff_aligned p nx turn).trans ?_
  constructor
  · have ny := fun h => nx (((plane_bridge p).origin turn).mpr h)
    exact fun a => ⟨e,ray_change p ab (ray_same p nx) ny a⟩
  rintro ⟨_,g⟩
  exact (ray_zero_iff p anc ab g).mp p.origin

#print axioms ray_test
#print axioms disjoint_iff_aligned
#print axioms disjoint_iff_silent
#print axioms disjoint_iff_spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
