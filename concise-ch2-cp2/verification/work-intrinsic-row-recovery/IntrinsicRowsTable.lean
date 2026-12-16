import IntrinsicRowsMeasure
import IntrinsicRowsActions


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

variable {R : X → X → Prop}

theorem ir_change (v : Equivalent Q R) (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ir_base R e o ∧ sc_cycle R e o := by
  have d : Bridge Q R Eq := by
    refine ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,?_⟩
    rintro x y a b rfl rfl
    exact v x y
  have p : DistinctAxis Q e := ir_distinct g (ir_shorten g c).2
  have s : DistinctAxis R e := by
    intro x y rx h
    exact p ((v.radial e x).mpr rx) ((ir_push_row d rfl rfl).mpr h)
  exact ⟨ir_base_map d rfl rfl g,ir_cycle_map d rfl rfl s g c⟩

/-- Test a supplied table against the very graph and label it returns. -/
def ir_table (K : X → X → X → Prop) :=
  ∃ e o, ir_base (Links K) e o ∧ sc_cycle (Links K) e o ∧
    Agree K (Dual (Links K) e true)

theorem ir_table_iff : cl_datum K ↔ Thin (Links K) ∧ ir_table K := by
  constructor
  · intro h
    obtain ⟨e,o,g,c,k⟩ := sc_table.mp h
    exact ⟨(ir_relax.mp g).1,e,o,(ir_relax.mp g).2,c,k⟩
  rintro ⟨p,e,o,g,c,k⟩
  exact sc_table.mpr ⟨e,o,ir_relax.mpr ⟨p,g⟩,c,k⟩

theorem ir_reproduce (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ir_table (Dual Q e true) := by
  have eq := (ir_read g c).1
  obtain ⟨b,t⟩ := ir_change eq g c
  exact ⟨e,o,b,t,eq.dual e true⟩

theorem ir_relation :
    ir_datum Q ↔ ∃ K : X → X → X → Prop, Equivalent Q (Links K) ∧ ir_table K := by
  constructor
  · rintro ⟨e,o,g,c⟩
    exact ⟨_,(ir_read g c).1,ir_reproduce g c⟩
  rintro ⟨K,v,e,o,g,c,_⟩
  exact ⟨e,o,ir_change v.reverse g c⟩

/-- An exact table fixes its unit even on the original names. -/
theorem ir_unit (g : ir_base Q e o) (c : sc_cycle Q e o)
    (b : ir_base Q a x) (r : sc_cycle Q a x) (v : Agree (Dual Q e true) (Dual Q a true)) :
    a=e := by
  have m := (ir_mark b r).2.1
  exact (ir_mark g c).2.2.1 x a (fun t => (v x t a).mpr (m t))

#print axioms ir_change
#print axioms ir_table
#print axioms ir_table_iff
#print axioms ir_reproduce
#print axioms ir_relation
#print axioms ir_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
