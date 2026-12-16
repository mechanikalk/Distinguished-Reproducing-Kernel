import ReturnContactMarked
import ReturnContactSignTrace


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

local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq
local notation "Vec" => (Rc × Rc)
local notation "Vec3" => (Rc × Rc × Rc)
local notation "Zc" => polar_code_zero
local notation "Ec" => polar_code_one (Links K) e
local notation "ng" => polar_code_neg
local notation "Sc" => polar_code_carrier Q e
local notation "Wc" => (Sc × Sc × Sc)


/-- Existence test on the recovered chart. All four signs are bound
    independently and both operators are arbitrary total relations. -/
def ct_pair (p : Spine Q e f o) :=
  let z := Zc p
  ∃ (A B : Wc → Wc → Prop) (v w : Sc × Sc) (s t i j : Bool),
    (∀ x, ∃ a, A x a) ∧ (∀ x, ∃ b, B x b) ∧
    ¬ ordered_eq2 v (z,z) ∧ ¬ ordered_eq2 w (z,z) ∧
    ct_samples p A v s t ∧ ct_samples p B w i j ∧ joint_trace p A B

theorem ct_quarter (r : ReturnsAt K e f o) :
    ct_pair r.spine ↔ ∃ u, mi_quarter r.spine u :=
  (ct_cycle r).symm.trans ((ordered_cycle_products r).trans (mi_quarter_full r).symm)

/-- On a returning chart, both a thermal response and the joint
    operator readings are necessary and together sufficient. -/
theorem ct_balance (r : ReturnsAt K e f o) :
    ct_input (Links K) e o ↔
    (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧ ct_pair r.spine := by
  have st := dual_tests_start.mp (links_tests r.datum)
  have g := (ir_relax.mp (sc_base_of st)).2
  refine Iff.trans (b := ex_sync (Links K) e o) ?_
    ((ex_difference r).trans (and_congr (ex_independent_iff r) (ct_quarter r).symm))
  exact ⟨fun h => (ct_global h).2.2.2,
    fun h => ct_marked.mpr ⟨g,(ex_sync_iff g).mp h⟩⟩

/-- Trivial conjugation precludes the product trace even if the
    two types of individual response are available. -/
theorem ct_trivial (r : ReturnsAt K e f o)
    (fixed : ∀ a, eqc (polar_code_star r.spine a) a) : ¬ ct_pair r.spine := by
  intro pair
  obtain ⟨a,ph⟩ := ((ordered_cycle_iff r).trans (ordered_phase_iff r)).mp ((ct_cycle r).mpr pair)
  exact (ordered_phase_orientations r ph).1
    ((polar_code_equivalence (Links K) e).trans
      ((polar_code_equivalence (Links K) e).symm (fixed a)) ph.1)

#print axioms ct_pair
#print axioms ct_quarter
#print axioms ct_balance
#print axioms ct_trivial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
