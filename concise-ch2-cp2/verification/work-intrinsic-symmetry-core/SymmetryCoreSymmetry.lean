import SymmetryCoreExamples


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

/-- An incidence pair preserves every paired reading, as
    soon as the chart has been recovered. The two motions on
    the second argument commute up to equality of rows. -/
theorem sc_compare (st : Start Q e f o) (m : sc_pair Q M N)
    (xu : M x u) (yv : N y v) {T U : X → X → Prop} (t : sc_pair Q T U) :
    ProbeHit Q T x y ↔ ProbeHit Q T u v := by
  have p := (start_iff.mp st).realizes.spine
  have n := sc_swap (fun _ _ => p.symmetric) m
  have exchange {a b c} (ya : T y a) (ab : N a b) (vc : T v c) :
      Q x a ↔ Q u c := by
    have row := st.2.1 o p.origin N T (sc_parallel p n) (sc_parallel p t)
      (sc_fixed p n) (sc_fixed p t) y v a b c yv ya ab vc
    exact (m.2.2 xu ab).trans
      ⟨fun h => p.symmetric ((row u).mp (p.symmetric h)),
       fun h => p.symmetric ((row u).mpr (p.symmetric h))⟩
  constructor
  · rintro ⟨a,ya,xa⟩
    obtain ⟨b,ab⟩ := n.1.1 a
    obtain ⟨c,vc⟩ := t.1.1 v
    exact ⟨c,vc,(exchange ya ab vc).mp xa⟩
  rintro ⟨c,vc,uc⟩
  obtain ⟨a,ya⟩ := t.1.1 y
  obtain ⟨b,ab⟩ := n.1.1 a
  exact ⟨a,ya,(exchange ya ab vc).mpr uc⟩

theorem sc_compare_all (st : Start Q e f o) (m : sc_pair Q M N)
    (xu : M x u) (yv : N y v) : SameProbes Q x y u v := by
  obtain ⟨r,s,_⟩ := sx_dual st
  apply probes_under s.reverse
  apply rl_all_read r
  intro T U g
  exact (sc_probe s).symm.trans ((sc_compare st m xu yv (sc_pair_of s g)).trans (sc_probe s))

theorem sc_pair_iff (st : Start Q e f o) :
    sc_pair Q M N ↔ rl_pair Q M N := by
  refine ⟨fun m => ⟨m.1,m.2.1,?_⟩,sc_basic⟩
  intro x y u v xu yv
  exact ⟨sc_compare_all st m xu yv,
    sc_compare_all st (sc_swap (sx_env_of st).1 m) yv xu⟩

/-- Both the simultaneous and the paired motions of the input
    are recovered exactly on the entire output table. -/
theorem sc_symmetries (st : Start Q e f o) :
    let A := Dual Q e true
    (∀ D, sc_turn Q D ↔ Transport A D) ∧
    ∀ M N, sc_pair Q M N ↔ LinkedPair A M N := by
  obtain ⟨r,s,_⟩ := sx_dual st
  have p := (start_iff.mp st).realizes.spine
  have sym := (sx_env_of st).1
  refine ⟨fun D => ⟨fun t => (r.coupled_iff D).mp (sc_coupled s t),fun t =>
    sc_turn_of sym (sx_graph sym p.origin p.unit) ((sx_symmetry st D).mp t)⟩,?_⟩
  intro M N
  exact ⟨fun m => rl_lift (OrbitEquation.read r.2) (ob_all r)
    (bn_move_pair s ((sc_pair_iff st).mp m)),sc_pair_of s⟩

#print axioms sc_compare
#print axioms sc_compare_all
#print axioms sc_pair_iff
#print axioms sc_symmetries
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
