import ReturnOrbitGrow
import ReturnOrbitDetect


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- One new radial sample admits a precise local test, including
    the silent point outside the unit's orbit. -/
theorem ro_square (r : ReturnsAt K e f o) (ra : Radial (Links K) e a) :
    ro_keep (Links K) (fun x => x=e) (fun x => x=e ∨ x=a) ↔
    ∃ w, Times (Links K) e f w w a := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  constructor
  · intro keep
    rcases rl_one_hit (rl_once_of r) ra with eq|⟨⟨M,N,m,ea⟩,_⟩
    · subst a
      exact ⟨o,p.times_zero_left (zero_axis p.origin)⟩
    apply keep _ (ro_detect p ab) e rfl _ _ _ (sc_basic m) a (.inr rfl) ea
    rintro _ _ _ _ rfl _
    exact ⟨_,p.unit_left (.inl rfl)⟩
  rintro ⟨w,ww⟩ S s x rfl old M N m y hy ey
  have se := old _ _ (sc_refl _) _ rfl rfl
  rcases hy with eq|rfl
  · exact eq.symm ▸ se
  have rw' := (product_axes ww).1
  rcases rl_one_hit (rl_once_of r) rw' with eq|⟨⟨U,V,u,ew⟩,_⟩
  · subst w
    have eq := p.incidence.rays.single ww (p.times_zero_left rw')
    exact (p.unit ((sc_origin m ey).mpr (eq.symm ▸ p.origin))).elim
  obtain ⟨b,wb⟩ := u.1.1 w
  have same := p.incidence.rays.single (sc_product p (sc_basic u) ew rw' wb) ww
  exact same ▸ ro_shift s (sc_basic u) ew wb se

#print axioms ro_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
