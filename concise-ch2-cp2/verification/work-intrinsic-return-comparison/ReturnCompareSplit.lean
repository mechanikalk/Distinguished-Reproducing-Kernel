import ReturnCompareClosed
import ReturnCompareLaw
import ReturnCompareBatch
import ReturnCompareStrict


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
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

theorem rv_native_split (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) :
    rv_closed K ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P) :=
  (rv_closed_iff h s r).trans ((lub_split h s).trans
    (and_congr ((rv_strict_iff h s r).trans (lim_equivalence h s)).symm Iff.rfl))

/-- Closing arbitrary weak comparisons, as opposed to just bounded growing
    histories, has a precisely identifiable logical consequence. -/
theorem rv_split (h : rf_solution Q e K L) :
    rv_closed K ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  obtain ⟨_,_,_,_,_,u⟩ := cx_source h
  have s := u.2.1
  obtain ⟨r,eq,_⟩ := sx_dual s
  have b := ex_equiv eq
  have t := start_equiv s eq
  obtain ⟨_,M,g⟩ := rf_old.mp u.1
  have law := rf_old.mpr ⟨(sc_base_of t).2.1,_,gr_exact.mpr
    (ex_transport (gr_exact.mp g) b rfl rfl t.1.axis)⟩
  exact (rv_bridge_closed_frame h u).trans ((rv_native_split law t r).trans
    (and_congr (rv_bridge_frame h u).symm Iff.rfl))

theorem rv_batch_cost (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) :
    rv_fill K ↔ rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P) :=
  (rv_fill_iff h s r).trans (rv_native_split h s r)

theorem rv_radial_cost (h : rf_solution Q e K L) (t : rv_return K) :
    Range.Unique K ↔ hr_lpo :=
  hr_cost_iff h ((rv_main h).mp t)

#print axioms rv_native_split
#print axioms rv_split
#print axioms rv_batch_cost
#print axioms rv_radial_cost
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
