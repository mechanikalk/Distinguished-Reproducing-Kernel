import ReturnOrbitObserve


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

/-- Common factorization at every row, on both halves of the same
    paired symmetry. The intermediate points are not chosen globally. -/
theorem ro_factor (r : ReturnsAt K e f o) (full : cl_full K)
    (m : sc_pair (Links K) M N) :
    ∃ U V, sc_pair (Links K) U V ∧
      (∀ x y z w, M x y → U x z → U z w → SameRow (Links K) y w) ∧
      (∀ x y z w, N x y → V x z → V z w → SameRow (Links K) y w) := by
  have s := dual_tests_start.mp (links_tests r.datum)
  have h := rl_lift (OrbitEquation.read r.2) (ob_all r) ((sc_pair_iff s).mp m)
  obtain ⟨a,ea⟩ := m.1.1 e
  obtain ⟨ra,na,_⟩ := script_sign_linked_read r h ea
  have rep := (rl_history r).mpr ((cl_iff r).mp full)
  obtain ⟨t,test⟩ := (rep a ra).resolve_left (fun eq => na (eq.symm ▸ r.spine.origin))
  obtain ⟨U,V,u,et,ta⟩ := (test a).mpr rfl
  have k := rl_lift (OrbitEquation.read r.2) (ob_all r) u
  obtain ⟨p,q⟩ := script_sign_determine r h (linked_join k k) r.spine.unit ea
    (show Chain U U e a from ⟨t,et,ta⟩) (fun _ => Iff.rfl)
  exact ⟨U,V,sc_basic u,fun x y z w xy xz zw => p x y w xy ⟨z,xz,zw⟩,
    fun x y z w xy xz zw => q x y w xy ⟨z,xz,zw⟩⟩

theorem ro_invariant (r : ReturnsAt K e f o) (full : cl_full K) :
    ro_law (Links K) := by
  intro S s M N m x y xy sx
  obtain ⟨U,V,u,p,_⟩ := ro_factor r full m
  obtain ⟨z,xz⟩ := u.1.1 x
  obtain ⟨w,zw⟩ := u.1.1 z
  exact ro_rows s (fun i => (p x y z w xy xz zw i).symm) (ro_shift s u xz zw sx)

#print axioms ro_factor
#print axioms ro_invariant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
