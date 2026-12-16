import ReturnCutSelection
import ReturnCutJoint
import ReturnFibreRecord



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


variable {L A B : X → X → X → Prop} {s s' : Bool}

/-- On any admissible pair, store the signed tables, the selection
    theorem for competitors, the finite comparison result, the exact
    extra return criterion and the readback rule at every finite depth. -/
theorem kc_record (g : kc_trial K L e f o) (n : Nat) :
    let R := fold_record K n
    let Q := KernelEdges K
    R (kc_trial K L e f o ∧ Start Q e f o ∧ Agree K (Dual Q e true) ∧
      Agree L (Dual Q e false)) ∧
    R (∀ A B i j, Equivalent Q (KernelEdges A) → kc_trial A B e i j →
      j=o ∧ Agree A K ∧ Agree B L) ∧
    R (IntrinsicChart K e f o ∧ PointLogic K) ∧
    R (∀ x, x≠o → ∀ S : X → Prop, Batch S →
      ∃ y d, fr_path K e f o x y d ∧ ∀ z j, S z → fr_path K e f o x z j →
        NormBelow (Links K) e f d j) ∧
    R (ir_datum (Links K) ↔ kc_fresh K e f o ∧ ∀ x, x≠o → ∃ h, kc_cut K e f o x h) ∧
    R (∀ k : Nat, ∀ P : Prop, fold_record K k P ↔ P) := by
  intro R Q
  have du := kc_trial_iff.mp g
  have r := datum_returns_at du.1
  have put := fold_write r n
  obtain ⟨_,_,_,_,_,_,rules⟩ := fr_record r n
  refine ⟨put _ ⟨g,kc_classify.mp g⟩,put _ ?_,
    put _ ⟨r.source.intrinsic_chart,r.source.point_logic⟩,
    put _ (fun _ nx _ fs => kc_finite r nx fs),put _ (kc_joint r),rules⟩
  intro A B i j w test
  have dv := kc_trial_iff.mp test
  exact ⟨du.1.spine.pin ((w.origin j).mpr dv.1.spine.origin),dv.unique du w.reverse⟩

/-- A single pair exists from the previously proved geometric base.
    Every eligible competing trial at those incidences and that unit
    gives exactly its cells, and the two signs are distinguishable. -/
theorem kc_from_base (base : dg_base Q e o) :
    ∃ K L f, Equivalent Q (KernelEdges K) ∧ kc_trial K L e f o ∧ ¬ Agree K L ∧
      (∀ A B i j, Equivalent Q (KernelEdges A) → kc_trial A B e i j →
        j=o ∧ Agree A K ∧ Agree B L) ∧
      ∀ n : Nat, fold_record K n (kc_trial K L e f o ∧
        Agree K (Dual Q e true) ∧ Agree L (Dual Q e false)) := by
  obtain ⟨f,st⟩ := dg_start.mp base
  obtain ⟨g,all⟩ := kc_select st
  exact ⟨_,_,_,(sx_table st).2,g,(kc_trial_iff.mp g).separate,all,
    fun n => fold_write (sx_dual st).1 n _
      ⟨g,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩⟩

#print axioms kc_record
#print axioms kc_from_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
