import ReturnCoTarget

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

theorem co_closure (r : ReturnsAt K e f o) :
    (∃ M, co_process (Links K) e o M) ↔ cl_full K := by
  have st := dual_tests_start.mp (links_tests r.datum)
  exact (co_single_iff st).symm.trans ((co_single_iff_roots st).trans
    ((script_sign_squares_iff r).symm.trans
      ((script_sign_history_iff r).symm.trans (cl_iff r).symm)))

theorem co_at_ceiling (r : ReturnsAt K e f o) (neg : Plus (Links K) e f e a o) :
    (∃ M, co_process (Links K) e o M) ↔ co_target (Links K) e o a ∧
      ∀ x (N : Nat), ∃ k : Nat, N ≤ k ∧
        ∃ w, Temperature.Response K e f x (2^(k+1)+1) (2^(k+1)) w :=
  (co_closure r).trans ((cl_cycle_ceiling r r.spine.unit).trans
    (and_congr ((cl_cycle r r.spine.unit).trans (co_negative r neg).symm) Iff.rfl))

/-- Force the two pieces of information simultaneously. The cycle
provides a skew-adjoint phase. The response indices may depend on x. -/
theorem co_thermal (r : ReturnsAt K e f o) (neg : Plus (Links K) e f e a o) :
    (∃ M, co_process (Links K) e o M) ↔ co_target (Links K) e o a ∧
      ∀ x, ∃ (n m : Nat) (w : X), 0 < m ∧ m+m < n+n+1 ∧
        Temperature.Response K e f x (n+n+1) (m+m) w :=
  (co_closure r).trans ((cl_star_iff r r.spine.unit).symm.trans
    ((cl_thermal r r.spine.unit).trans
      (and_congr ((cl_cycle r r.spine.unit).trans (co_negative r neg).symm) Iff.rfl)))

theorem co_phase (r : ReturnsAt K e f o) (neg : Plus (Links K) e f e a o)
    (h : co_target (Links K) e o a) :
    ∃ i, AxialPhase (Links K) e f o i := by
  obtain ⟨i,j,v⟩ := (Cycle.roots r).mpr ((ordered_cycle_iff r).mp ((co_negative r neg).mp h))
  exact ⟨i,j,(Cycle.output_iff r).mp v⟩

theorem co_balance_record (r : ReturnsAt K e f o) (neg : Plus (Links K) e f e a o) (n : Nat) :
    fold_record K n (
      ((∃ M, co_process (Links K) e o M) ↔ co_target (Links K) e o a ∧
        ∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      ((∃ M, co_process (Links K) e o M) ↔ cl_full K) ∧
      (co_target (Links K) e o a → ∃ i, AxialPhase (Links K) e f o i)) :=
  (fold_iff r n _).mpr ⟨co_balance r neg,co_closure r,co_phase r neg⟩

#print axioms co_closure
#print axioms co_at_ceiling
#print axioms co_thermal
#print axioms co_phase
#print axioms co_balance_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
