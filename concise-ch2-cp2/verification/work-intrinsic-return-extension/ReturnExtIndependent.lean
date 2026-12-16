import ReturnExtSync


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

variable {U V : X → X → Prop}
variable {S : X → Prop} {W : (X → X → Prop) → X → X → Prop}

/-- Keep the same two tests, but allow their stages to be chosen
    independently. -/
def ex_independent (Q : X → X → Prop) (e o : X) :=
  sx_return Q e ∧ ∃ S W, sc_run Q e S W ∧ ex_readout Q e o W

theorem ex_weaken (h : ex_sync Q e o) : ex_independent Q e o := by
  obtain ⟨S,W,run,atE,ret,w⟩ := h
  exact ⟨⟨S,sc_layer run,atE,ret⟩,S,W,run,w⟩

theorem ex_first (r : ReturnsAt K e f o) :
    ex_readout (Links K) e o (fun M => M) ↔ ex_once (Links K) := by
  have st := dual_tests_start.mp (links_tests r.datum)
  constructor
  · intro h
    apply ex_local
    apply (ex_global_one r).mp
    intro M N m
    obtain ⟨a,ea⟩ := m.1.1 e
    obtain ⟨U,V,D,z,b,t⟩ := ex_axis r.spine.origin r.spine.unit h m ea
    exact ⟨e,a,U,V,D,z,b,r.spine.unit,ea,t⟩
  intro h
  exact ex_write st (fun M N m a ea => h M N m e a ea) (sc_first _ _)

/-- The separate returns encode precisely the thermal response. -/
theorem ex_independent_iff (r : ReturnsAt K e f o) :
    ex_independent (Links K) e o ↔ ∀ x, ∃ w, Temperature.Response K e f x 3 2 w := by
  refine Iff.trans ?_ ((ex_first r).trans (ex_thermal r))
  constructor
  · rintro ⟨_,S,W,run,h⟩
    intro a ra
    exact (h a ra).imp id fun ⟨U,V,D,g,d,w⟩ => ⟨U,V,_,g,sc_pair_run run d,w⟩
  intro h
  exact ⟨sx_return_of (dual_tests_start.mp (links_tests r.datum)),_,_,sc_first _ _,h⟩

theorem ex_synchronized (r : ReturnsAt K e f o) :
    ex_sync (Links K) e o ↔ positive_joint K := by
  have st := dual_tests_start.mp (links_tests r.datum)
  have g := (ir_relax.mp (sc_base_of st)).2
  exact (ex_sync_iff g).trans ((sc_marked st).trans
    ((rl_history r).trans (script_sign_history_iff r)))

/-- Exactly the previously recovered compact cycle is gained
    by imposing a common stage on the two returns. -/
theorem ex_difference (r : ReturnsAt K e f o) :
    ex_sync (Links K) e o ↔
      ex_independent (Links K) e o ∧ ∃ u, mi_quarter r.spine u :=
  (ex_synchronized r).trans ((positive_cycle_iff r).trans (and_comm.trans
    (and_congr (ex_independent_iff r).symm
      ((ordered_cycle_products r).trans (mi_quarter_full r).symm))))

theorem ex_sync_law (r : ReturnsAt K e f o) :
    ex_sync (Links K) e o ↔ ex_twice (Links K) :=
  (ex_synchronized r).trans ((script_sign_history_iff r).symm.trans
    ((cl_iff r).symm.trans ((ro_iff r).symm.trans (ex_law r).symm)))

#print axioms ex_independent
#print axioms ex_weaken
#print axioms ex_first
#print axioms ex_independent_iff
#print axioms ex_synchronized
#print axioms ex_difference
#print axioms ex_sync_law
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
