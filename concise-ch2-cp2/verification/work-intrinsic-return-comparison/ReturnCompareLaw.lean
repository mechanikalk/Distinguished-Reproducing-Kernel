import ReturnCompareClock
import ReturnComparePeaks
import ReturnCompareStages
import ReturnCompareCarrier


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

theorem rv_strict_iff (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) : rv_return K ↔ lim_strict (Links K) e f o :=
  (rv_clock r).trans ⟨rv_to_strict s r,
    fun strict => rv_numbered_of h s r ((lim_rise_iff h s).mpr strict)⟩

theorem rv_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    rv_return K ↔ dy_law R E O := by
  have s := u.2.1
  obtain ⟨r,eq,_⟩ := sx_dual s
  have b := ex_equiv eq
  have t := start_equiv s eq
  obtain ⟨_,M,g⟩ := rf_old.mp u.1
  have law := rf_old.mpr ⟨(sc_base_of t).2.1,_,gr_exact.mpr
    (ex_transport (gr_exact.mp g) b rfl rfl t.1.axis)⟩
  exact (rv_bridge_frame h u).trans ((rv_strict_iff law t r).trans
    ((dy_equiv law t).symm.trans
      ⟨dy_law_forward t.1.axis s.1.axis b.flip rfl rfl,
       dy_law_forward s.1.axis t.1.axis b rfl rfl⟩))

/-- For a solution, the compact table alone detects unique simultaneous
    realization on the recovered line, even with repeated row names. -/
theorem rv_main (h : rf_solution Q e K L) : rv_return K ↔ dy_incidence Q := by
  obtain ⟨_,_,_,_,_,u⟩ := cx_source h
  exact (rv_frame h u).trans (hr_dy_frame h u).symm

theorem rv_hit (h : rf_solution Q e K L) (uniq : Range.Unique K) :
    rv_return K ↔ hr_incident Q :=
  (rv_main h).trans (hr_hit_iff h uniq).symm

#print axioms rv_strict_iff
#print axioms rv_frame
#print axioms rv_main
#print axioms rv_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
