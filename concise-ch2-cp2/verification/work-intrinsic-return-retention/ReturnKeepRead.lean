import ReturnShiftSelection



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


variable {L A B : X → X → X → Prop}


/-- Once a trial has the geometry and the orbit test has been reduced
    to exhaustion, the readback is fixed. This lemma does not require
    the original table to be total or constant on all equal probes. -/
theorem kp_read (w : Trial K e f o) (h : Start (Links K) e f o)
    (roles : ∀ {x y}, Role K x y → SameRow (Links K) x y)
    (clock : ∀ t, TableReturnTo (Links K) K e f o t ↔ Exhaustion (Links K) e f o t) :
    Agree (SaturatedRead K e f (JointRead K e f o)) (Dual (Links K) e true) := by
  have d := dual_tests_start.mpr h
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have rows {x y : X} (v : Variation K e f x y) : SameRow (Links K) x y :=
    v.elim roles (fun u => p.separate u.1 u.2)
  have walk {x y : X} (v : ChainAt K e f x y) : SameRow (Links K) x y :=
    v (SameRow (Links K) x) (fun _ _ u r t => (r t).trans (rows u t)) (fun _ => Iff.rfl)
  have sat : Agree (SaturatedRead K e f (JointRead K e f o)) (JointRead K e f o) := by
    intro x y z
    exact ⟨fun ⟨_,_,l,r,k⟩ => (joint_read_rows e f o (walk l) (walk r) z).mpr k,
      fun k => ⟨_,_,chain_at_self K e f x,chain_at_self K e f y,k⟩⟩
  have entry (x y z : X) := (shift_entry p x y z).trans (row_factor p a x y z).symm
  have obs : Agree (Observe (Links K) K e f o) (Renew (Links K) e f o) := by
    intro x y z
    constructor
    · rintro ⟨i,t,b,tick,stop,base,run⟩
      exact ⟨i,t,(entry _ _ _).mp tick,(clock t).mp stop,b,(entry _ _ _).mp base,run⟩
    rintro ⟨i,t,tick,stop,b,base,run⟩
    exact ⟨i,t,b,(entry _ _ _).mpr tick,(clock t).mpr stop,(entry _ _ _).mpr base,run⟩
  have val := (renew_unique d (sx_table h).1 (sx_table h).2).2
  intro x y z
  exact (sat x y z).trans ((joint_direct p w a x y z).trans
    ((direct_observe p K x y z).trans ((obs x y z).trans (val x y z).symm)))

#print axioms kp_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
