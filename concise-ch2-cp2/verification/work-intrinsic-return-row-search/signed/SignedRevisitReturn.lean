import SignedStages
import SignedSymmetryDual
import TrackMarksHistoryBridge
import TransportRoot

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

/-- Keep the original compact table, including the names of its outputs.
    The turn law recovers the frame and the original return identifies
    the positive face entry by entry. -/
theorem hs_heat_faces (r : ReturnsAt K e f o) (closed : hs_axis_closure (Links K) e) :
    rax_solution (Links K) e K (Dual (Links K) e false) := by
  have st := dual_tests_start.mp (links_tests r.datum)
  have law := (hs_start_law st).mp closed
  have base := (sgl_equation.mp (tn_direct law)).1
  have sol : rf_solution (Links K) e K (Dual (Links K) e false) :=
    sgl_equation.mpr ⟨base,(Release.geometry r).2.2.2,fun _ _ _ => Iff.rfl⟩
  obtain ⟨g,M,D,P,w,_⟩ := tx_present r sol
  obtain ⟨first,second⟩ := (tl_formula w).mp (tmh_readings w r sol)
  exact rax_solution_iff.mpr (au_criterion.mpr ⟨o,g,M,D,P,w,first,second⟩)

/-- The second face can now be computed directly on the original table. -/
theorem hs_heat_pair (r : ReturnsAt K e f o) :
    hs_axis_closure (Links K) e ↔ rax_solution (Links K) e K (hs_dual K) := by
  constructor
  · intro closed
    have pair := hs_heat_faces r closed
    exact hs_replace_tables pair (fun _ _ _ => Iff.rfl) (hs_group_duality pair).1
  intro pair
  have st := dual_tests_start.mp (links_tests r.datum)
  exact (hs_start_frame st).mpr (hs_frame_support.mpr ⟨_,_,pair⟩)

/-- On the forward path only the old pairs at the marked column have
    to appear. Neither finite stages nor coverage of other pairs is used. -/
theorem hs_revisit_pair (r : ReturnsAt K e f o) {I : Type} {W : I → X → Prop}
    (seen : ∀ x, ∃ i, W i e ∧ W i x) (test : hs_revisit K e W) :
    rax_solution (Links K) e K (hs_dual K) :=
  (hs_heat_pair r).mp ((hs_heat_full r).mpr (hs_revisit_full r seen test))

#print axioms hs_heat_faces
#print axioms hs_heat_pair
#print axioms hs_revisit_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
