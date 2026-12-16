import PencilTable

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


open Release
variable {S : X → Prop} {n l : Nat} {d' u' v' x' y' : X}

/-- A quarter-turn cannot fix a non-origin row. -/
theorem plane_separates (p : Spine Q e f o) (nx : ¬ Origin Q x)
    (turn : Cycle.Plane Q e f o x y) : ¬ SameRow Q x y := by
  intro same
  have again : Cycle.Plane Q e f o y y := by
    obtain ⟨a,b,c,gx,bc,gy⟩ := turn
    obtain ⟨d,h,g⟩ := p.cover y
    obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx g same
    exact ⟨_,_,_,g,bc,gy⟩
  have h := (plane_square p x y).mp ⟨y,turn,again⟩
  exact nx ((half_fixed p h same).symm ▸ p.origin)

/-- The two incidence rows of a nonzero point and its quarter-turn
    have disjoint support exactly when the motion acts by a scalar
    there. The equality branch of radial incidence is impossible. -/
theorem gap_iff (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (turn : Cycle.Plane (Links K) e f o x y) :
    (¬ ∃ z, Links K x z ∧ Links K y z) ↔ ∃ i, ProjectiveScale (Links K) e i x y := by
  have p := r.spine
  constructor
  · exact fun no => radial_scale p nx (.inr no)
  rintro ⟨_,_,_,_,d,_,g,row⟩ ⟨z,xz,yz⟩
  rcases d.ray g with eq|no
  · apply plane_separates p nx turn
    exact eq.symm ▸ row
  exact no ⟨z,xz,(row z).mpr yz⟩

#print axioms plane_separates
#print axioms gap_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
