import ReturnExtRound
import ReturnExtCommon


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

variable {R S T U V : X → X → Prop}
variable {H : (X → X → Prop) → Prop}

/-- A square motion gives a meeting. Its two legs, in the
    opposite order, supply the common motion. -/
theorem ex_sample_one (r : ReturnsAt K e f o) (law : ro_law (Links K)) :
    ex_sample (Links K) (fun D => sc_pair (Links K) D D) := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  intro M N m
  obtain ⟨a,ea⟩ := m.1.1 e
  obtain ⟨z,zz⟩ := law _ (ro_detect p ab) M N m e a ea ⟨e,p.unit_left (.inl rfl)⟩
  have na := fun null => p.unit ((sc_origin m ea).mpr null)
  have nz := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr zz) na).1
  obtain ⟨V,t⟩ := script_sign_linked_scale r (product_axes zz).1 nz
  have g := sc_basic (rl_old r t)
  have ez := ordered_central_mark p (product_axes zz).1
  obtain ⟨y,zy⟩ := g.1.1 z
  have eq := p.incidence.rays.single (sc_product p g ez (product_axes zz).1 zy) zz
  subst y
  obtain ⟨b,bz⟩ := g.2.1.2.1 z
  have st := dual_tests_start.mp (links_tests r.datum)
  exact ⟨e,a,_,V,_,z,b,p.unit,ea,g,ex_product st g,ez,bz,z,bz,zy⟩

/-- No temperature response or classification by signs is used
    in either implication of this equivalence. -/
theorem ex_law (r : ReturnsAt K e f o) : ex_twice (Links K) ↔ ro_law (Links K) := by
  refine (ex_split r).trans ⟨fun h =>
    ex_observe (dual_tests_start.mp (links_tests r.datum)) h.1 h.2,?_⟩
  intro law
  exact ⟨ex_local ((ex_global_one r).mp (ex_sample_one r law)),
    fun S s D g => law S s D D g⟩

theorem ex_all (r : ReturnsAt K e f o) :
    ro_law (Links K) ↔ ex_whole (Links K)
      (fun D => ∃ C, sc_pair (Links K) C C ∧ D = Chain C C) :=
  (ex_law r).symm.trans ⟨fun h => (ex_global_two r).mp (ex_pick r.spine.unit h),ex_local⟩

#print axioms ex_sample_one
#print axioms ex_law
#print axioms ex_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
