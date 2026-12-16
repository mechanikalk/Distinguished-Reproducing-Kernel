import ReturnResidualMarked
import ReturnResidualMeeting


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

theorem rs_two_iff (st : Start Q e f o) : rs_two Q e o ↔ rs_input Q e o := by
  have p := (start_iff.mp st).realizes.spine
  have g := (ir_relax.mp (sc_base_of st)).2
  constructor
  · intro h
    apply rs_restrict g
    apply (sc_marked st).mpr
    apply (ex_chart st).mp
    intro M N m
    obtain ⟨a,ea⟩ := m.1.1 e
    have ao : a≠o := fun eq => p.unit ((sc_origin m ea).mpr (eq.symm ▸ p.origin))
    obtain ⟨U,V,D,z,b,t,u,d,ez,bz,bt,ta⟩ :=
      (h a ((p.aligned_axis a).mp (m.1.aligned ea))).resolve_left ao
    exact ⟨e,a,U,V,_,z,b,p.unit,ea,u,⟨D,d,rfl⟩,ez,bz,t,bt,ta⟩
  intro h a
  exact rs_halves g.1 p.unit p.origin (sx_env_of st).2.2.2.1 h.2.2.2.1

theorem rs_paths_iff (st : Start Q e f o) : rs_paths Q e o ↔ rs_two Q e o := by
  have p := (start_iff.mp st).realizes.spine
  exact ⟨fun h _ => rs_halves (sx_env_of st).1 p.unit p.origin (sx_env_of st).2.2.2.1 h,
    fun h => ((rs_two_iff st).mp h).2.2.2.1⟩

theorem rs_balance (r : ReturnsAt K e f o) :
    rs_two (Links K) e o ↔ (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      ct_pair r.spine :=
  (rs_two_iff (dual_tests_start.mp (links_tests r.datum))).trans
    (rs_contact.trans (ct_balance r))

/-- A one-step meeting at one live input per paired motion, and a
    single two-step meeting ending in incidence with its starting
    point, recover all the two-step returns. -/
theorem rs_one_extra (r : ReturnsAt K e f o) :
    rs_two (Links K) e o ↔
      ex_sample (Links K) (fun D => sc_pair (Links K) D D) ∧
      (∃ M N D x z b t y, sc_pair (Links K) M N ∧ sc_pair (Links K) D D ∧
      M x z ∧ N b z ∧ D b t ∧ D t y ∧ Links K y x) := by
  apply (rs_balance r).trans
  apply and_congr _ (rs_meeting r).symm
  exact ⟨fun h => (ex_global_one r).mpr (ex_from_heat r h),
    fun h => ex_heat r (ex_local ((ex_global_one r).mp h))⟩

#print axioms rs_two_iff
#print axioms rs_paths_iff
#print axioms rs_balance
#print axioms rs_one_extra
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
