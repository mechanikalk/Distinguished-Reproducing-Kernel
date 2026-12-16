import ReturnMidRestart
import ReturnMidCommon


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

variable {L : X → X → X → Prop}

variable {R S T U V : X → X → Prop}

/-- The test here asks only for a fresh starting chart in the second branch. -/
theorem mi_recovery :
    cl_datum K ↔ WholeComparison K ∧ (∃ x, mi_grow (Links K) x) ∧ mi_returns (Links K) := by
  refine mi_exact.trans ?_
  constructor
  · rintro ⟨w,g,h⟩
    obtain ⟨_,_,_,r⟩ := comparison_one.mp w
    exact ⟨w,g,(mi_start_iff (nx_partner r)).mp h⟩
  rintro ⟨w,g,h⟩
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  exact ⟨w,g,(mi_start_iff (nx_partner r)).mpr h⟩

theorem mi_law (st : Start Q e f o) (m : sc_pair Q M N) (law : ro_law Q) :
    ro_law (ProbeHit Q M) :=
  fun S obs _ _ p => law S (fun _ _ h => obs _ _ ((mi_pairs st m).mpr h))
    _ _ ((mi_pairs st m).mp p)

/-- Each successful restart inherits the full unmarked datum. -/
theorem mi_cycle (d : cl_datum K) :
    ∀ M, sc_pair (Links K) M (Reverse M) →
      (∃ x, ProbeHit (Links K) M x x) ∨ sc_datum (ProbeHit (Links K) M) := by
  intro M m
  obtain ⟨w,law⟩ := ro_exact.mp d
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  have st := dual_tests_start.mp (links_tests r.datum)
  exact ((mi_recovery.mp d).2.2 M m).imp (fun h => h)
    (fun h => ro_binary.mpr ⟨h,mi_law st m law⟩)

/-- The reverse implication uses the identity assignment alone.
    This equivalence records closure and does not imply existence. -/
theorem mi_cycle_iff :
    cl_datum K ↔ WholeComparison K ∧
      ∀ M, sc_pair (Links K) M (Reverse M) →
        (∃ x, ProbeHit (Links K) M x x) ∨ sc_datum (ProbeHit (Links K) M) := by
  refine ⟨fun d => ⟨(ro_exact.mp d).1,mi_cycle d⟩,?_⟩
  rintro ⟨w,c⟩
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  have h := (c Eq (mi_id _)).resolve_left (mi_plus (nx_partner r)).2
  exact ro_exact.mpr ⟨w,ro_move identity_probe (ro_binary.mp h).2⟩

theorem mi_binary_cycle (h : sc_datum Q) (m : sc_pair Q M (Reverse M)) :
    (∃ x, ProbeHit Q M x x) ∨ sc_datum (ProbeHit Q M) := by
  obtain ⟨K,s,d⟩ := sc_iff.mp h
  have t : Equivalent (ProbeHit Q M) (ProbeHit (Links K) M) :=
    fun _ _ => exists_congr fun _ => and_congr Iff.rfl (s _ _)
  apply (mi_cycle d M (ro_pair_move s m)).imp
  · exact fun ⟨x,l⟩ => ⟨x,(t _ _).mpr l⟩
  intro g
  obtain ⟨R,u,c⟩ := sc_iff.mp g
  exact sc_iff.mpr ⟨R,fun x y => (t x y).trans (u x y),c⟩

#print axioms mi_recovery
#print axioms mi_law
#print axioms mi_cycle
#print axioms mi_cycle_iff
#print axioms mi_binary_cycle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
