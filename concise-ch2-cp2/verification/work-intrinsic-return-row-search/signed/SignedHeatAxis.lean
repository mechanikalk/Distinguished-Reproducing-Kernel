import Init.PropLemmas
import SignedStartAxis
import SignedFrameInput
import ReturnTurnOrbit
import UnitReturn
import ClosureThermal
import ReturnMidTurn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- A start with closed axis supplies a frame at this very mark.
    In the converse only the closure clause of the frame is used. -/
theorem hs_start_frame (st : Start Q e f o) :
    hs_axis_closure Q e ↔ ∃ a b R N, hs_frame_input Q e a b R N := by
  constructor
  · intro closed
    have sol := tn_direct ((hs_start_law st).mp closed)
    have marked := (rw_pointed.mp ⟨_,_,sol⟩).1
    exact hs_frame_support.mpr (un_support.mp marked)
  rintro ⟨_,_,_,_,frame⟩
  exact frame.2

/-- Work on the given contact relation and retain its proposed unit. -/
theorem hs_heat_joint (r : ReturnsAt K e f o) :
    hs_axis_closure (Links K) e ↔ positive_joint K :=
  (hs_start_roots (dual_tests_start.mp (links_tests r.datum))).trans
    (script_sign_squares_iff r).symm

/-- The product laws and the response at every point must hold together. -/
theorem hs_heat_products (r : ReturnsAt K e f o) :
    hs_axis_closure (Links K) e ↔
      (∃ d, ordered_products r.spine d) ∧
      ∀ x, ∃ w, Temperature.Response K e f x 3 2 w :=
  (hs_heat_joint r).trans ((positive_cycle_iff r).trans
    (and_congr (ordered_cycle_products r) Iff.rfl))

/-- Replace both operator laws by their one quarter-turn test. -/
theorem hs_heat_quarter (r : ReturnsAt K e f o) :
    hs_axis_closure (Links K) e ↔
      (∃ u, mi_quarter r.spine u) ∧
      ∀ x, ∃ w, Temperature.Response K e f x 3 2 w :=
  (hs_heat_products r).trans (and_congr (mi_quarter_full r).symm Iff.rfl)

/-- Reversal of successful probes and axial closure have the same strength. -/
theorem hs_heat_full (r : ReturnsAt K e f o) :
    hs_axis_closure (Links K) e ↔ cl_full K :=
  (hs_heat_joint r).trans ((script_sign_history_iff r).symm.trans (cl_iff r).symm)

/-- An equivalent test approaching the decay threshold. The index can
    depend on the point and the requested depth. -/
theorem hs_heat_ceiling (r : ReturnsAt K e f o) :
    hs_axis_closure (Links K) e ↔ cl_identity K e ∧
      ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
        ∃ w, Temperature.Response K e f x (2^(k+1)+1) (2^(k+1)) w :=
  (hs_heat_full r).trans (cl_cycle_ceiling r r.spine.unit)

#print axioms hs_start_frame
#print axioms hs_heat_joint
#print axioms hs_heat_products
#print axioms hs_heat_quarter
#print axioms hs_heat_full
#print axioms hs_heat_ceiling
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
