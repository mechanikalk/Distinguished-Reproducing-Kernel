import RayUnit
import RayMirror
import RayQuadrance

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


theorem mixed_self (p : Spine Q e f o) (s : Cycle.Exchange Q e f x z)
    (t : Cycle.Plane Q e f o x y) (a : X) :
    Projective.pairing Q e y z a ↔ Projective.pairing Q e z y a := by
  obtain ⟨w,sw⟩ := exchange_total p y
  have back : Cycle.Plane Q e f o w z := by
    obtain ⟨b,c,d,gx,neg,gy⟩ := t
    exact ⟨b,d,c,exchange_coords p sw gy,(Seed.moves p.incidence p.moves).commute p.origin neg,
      exchange_coords p s gx⟩
  exact (plane_pair p t back a).symm.trans (exchange_adjoint p s sw a).symm

/-- The two original entries are tested against the constant row.
    No assertion about either entry separately supplies the result. -/
theorem two_cells (r : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (s : Cycle.Exchange (Links K) e f x z) (t : Cycle.Plane (Links K) e f o x y) :
    K x z e ∧ K y z e ↔ ¬ ∃ w, Links K x w ∧ Links K y w := by
  have p := r.spine
  constructor
  · rintro ⟨xz,yz⟩
    have nz : ¬ Origin (Links K) z := by
      intro hz
      have eq := p.pin hz
      subst z
      have xx := (exchange_pair p s s o).mpr (pair_zero_left p o)
      exact nx (diagonal_null p xx)
    have left := (unit_iff_perp r (x:=x) (y:=z)
      (fun a => (exchange_adjoint p s s a).mpr)).mp xz
    have right := (unit_iff_perp r (x:=y) (y:=z)
      (fun a => (mixed_self p s t a).mp)).mp yz
    exact (disjoint_iff_silent p nx t).mpr ⟨z,nz,
      axes_probe p nz (pair_zero_left p z) left,axes_probe p nz (pair_zero_left p z) right⟩
  intro gap
  obtain ⟨i,sc⟩ := (gap_iff r nx t).mp gap
  obtain ⟨left,right⟩ := eigen_perp r nx t sc s
  exact ⟨Range.copy_entry r (r.1.1 z) (pair_zero_left p z) left,
         Range.copy_entry r (r.1.1 z) (pair_zero_left p z) right⟩

/-- Two comparisons of a single orbit force the central square root. -/
theorem cell_selection (r : ReturnsAt K e f o) :
    (∃ x y z, ¬ Origin (Links K) x ∧ Cycle.Exchange (Links K) e f x z ∧
      Cycle.Plane (Links K) e f o x y ∧ K x z e ∧ K y z e) ↔ CentreRoots K := by
  refine Iff.trans ?_ ((ray_test r).trans (roots r))
  constructor
  · rintro ⟨x,y,z,nx,s,t,cells⟩
    exact ⟨x,y,nx,t,(two_cells r nx s t).mp cells⟩
  rintro ⟨x,y,nx,t,gap⟩
  obtain ⟨z,s⟩ := exchange_total r.spine x
  exact ⟨x,y,z,nx,s,t,(two_cells r nx s t).mpr gap⟩

#print axioms mixed_self
#print axioms two_cells
#print axioms cell_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
