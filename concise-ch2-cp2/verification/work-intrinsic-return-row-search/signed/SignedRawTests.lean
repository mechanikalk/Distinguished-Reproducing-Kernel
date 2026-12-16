import SignedRawPoint
import SignedRawMotion
import SignedRawConflict
import SignedRebuild

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- On the partner face the marked diagonal reads zero. The same
    closing point e works for the entire point test. -/
theorem hs_raw_point_partner (s : rax_solution (Links L) e K L) : hs_point_return L := by
  obtain ⟨o,f,M,D,P,w,_,second⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have blank := ra_origin w
  have oo := ((an_group w).reversible.zero blank o).1
  have mirror := (hs_raw_mirror w (am_null w)).mpr oo
  have unit (x : X) := (second x o e).mpr (ac_unit w (ap_null w blank x)).2
  have ee := (second e e o).mpr (ac_marks w).1
  exact ⟨o,e,o,o,blank,unit o,ee,mirror,fun _ x _ =>
    ⟨e,o,o,o,e,e,ee,ee,mirror,unit x,unit o,unit x,unit o⟩⟩

/-- Both literal tests hold on each face, on the supplied point type.
    Centrality in each path is stated using just that table. -/
theorem hs_raw_tests (s : rax_solution Q e K L) :
    (hs_point_return K ∧ hs_path_return K) ∧ (hs_point_return L ∧ hs_path_return L) := by
  obtain ⟨first,second⟩ := hs_both_inputs s
  exact ⟨⟨hs_raw_point first,hs_raw_path first⟩,hs_raw_point_partner second,
    hs_raw_path_partner first⟩

/-- A nonempty fixed table supplies the point and path statements
    without a unit orientation, an output function or a row code. -/
theorem hs_raw_fixed (pop : ∃ x y z, K x y z)
    (fixed : ∀ x y z, hs_rebuild K x y z ↔ K x y z) :
    hs_point_return K ∧ hs_path_return K := by
  obtain ⟨_,s|s⟩ := hs_face_runs.mp (hs_rebuild_fixed.mpr ⟨pop,fixed⟩)
  · exact (hs_raw_tests s).1
  exact (hs_raw_tests s).2

#print axioms hs_raw_point_partner
#print axioms hs_raw_tests
#print axioms hs_raw_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
