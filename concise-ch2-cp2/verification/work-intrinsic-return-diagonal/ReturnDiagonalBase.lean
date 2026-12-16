import ReturnDiagonalHistory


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

/-- Keep the geometric return of directions. In each paired frame,
    transport the reference to the target once. No square root of this
    transport is requested. All marks remain points of Q. -/
def dg_base (Q : X → X → Prop) (e o : X) :=
  sc_base Q e o ∧ (∀ x, sx_next Q (sx_quiet Q e) x ↔ Aligned Q e x) ∧
    sc_read Q e o (fun M => M)

/-- One transport in every paired frame is equivalent to the original
    geometry supplied by Start, with the auxiliary mark existential. -/
theorem dg_start : dg_base Q e o ↔ ∃ f, Start Q e f o := by
  constructor
  · rintro ⟨g,turn,one⟩
    exact sc_plain.mp ⟨g,sx_fold e turn,_,_,sc_first Q e,one⟩
  rintro ⟨_,h⟩
  exact ⟨sc_base_of h,fun z => sn_cycle h e z (sx_mark (sx_env_of h)),sc_first_of h⟩

/-- Characterize admissibility with a single measured unit on every
    successive evaluation. Neither the unit nor the geometry is replaced
    by a different one in the converse. -/
theorem dg_representation : dg_base Q e o ↔
    Origin Q o ∧ ∃ K, Equivalent Q (Links K) ∧ WholeComparison K ∧ dg_uniform K e := by
  constructor
  · intro h
    obtain ⟨f,st⟩ := dg_start.mp h
    obtain ⟨r,v,_⟩ := sx_dual st
    exact ⟨h.1.2.2.1,_,v,datum_full r.datum,(dg_uniform_iff r e).mpr rfl⟩
  rintro ⟨zero,K,v,w,test⟩
  obtain ⟨a,f,z,r⟩ := comparison_one.mp w
  have t : RealizesTable Q a f z K :=
    ⟨r.datum,fun x y => (v x y).trans (r.expand.edges x y)⟩
  have ea := (dg_uniform_iff r e).mp test
  have oz := t.spine.pin zero
  subst z
  subst a
  exact dg_start.mpr ⟨f,(start_realizes.mp t).1⟩

/-- The precise remaining demand at these same marks is the use of
    two copies of one and the same motion for each target. -/
theorem dg_distinction :
    Thin Q ∧ ir_base Q e o ∧ sc_cycle Q e o ↔ dg_base Q e o ∧ sc_repeat Q e o := by
  constructor
  · rintro ⟨thin,g,c⟩
    obtain ⟨ang,rep⟩ := (ptl_two g).mp c
    obtain ⟨_,_,run,_,_,read⟩ := c
    exact ⟨⟨ir_relax.mpr ⟨thin,g⟩,ang,sc_single run read⟩,rep⟩
  rintro ⟨⟨base,ang,_⟩,rep⟩
  obtain ⟨thin,g⟩ := ir_relax.mp base
  exact ⟨thin,g,(ptl_two g).mpr ⟨ang,rep⟩⟩

#print axioms dg_base
#print axioms dg_start
#print axioms dg_representation
#print axioms dg_distinction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
