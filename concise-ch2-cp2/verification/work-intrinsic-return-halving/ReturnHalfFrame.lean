import ReturnHalfBridge
import ReturnHalfSeparation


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

/-- Shrinking intervals on the recovered line detect exactly the
    uniqueness of the compact radial fixed state on the original names. -/
theorem hr_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    Range.Unique K ↔ hr_finite R E O := by
  obtain ⟨G,d,_,k,_⟩ := gp_frame h u
  have s := u.2.1
  obtain ⟨r,eq,_⟩ := sx_dual s
  have b := ex_equiv eq
  have t := start_equiv s eq
  obtain ⟨_,M,g⟩ := rf_old.mp u.1
  have law := rf_old.mpr ⟨(sc_base_of t).2.1,_,gr_exact.mpr
    (ex_transport (gr_exact.mp g) b rfl rfl t.1.axis)⟩
  exact (ir_unique_map d k).trans ((hr_radial law t r).trans
    ⟨hr_finite_forward t.1.axis s.1.axis b.flip rfl rfl,
     hr_finite_forward s.1.axis t.1.axis b rfl rfl⟩)

theorem hr_dy_frame (h : rf_solution Q e K L) (u : cx_frame K e R E F O) :
    dy_incidence Q ↔ dy_law R E O :=
  (dy_on h).symm.trans ((dy_unmark h).trans (dy_frame h u))

theorem hr_hit_iff (h : rf_solution Q e K L) (uniq : Range.Unique K) :
    hr_incident Q ↔ dy_incidence Q := by
  obtain ⟨_,_,_,_,_,u⟩ := cx_source h
  have fin := (hr_frame h u).mp uniq
  have sep := hr_single_of u.1 u.2.1
    (hr_bound_excludes u.2.1 ((hr_finite_iff u.1 u.2.1).mp fin))
  exact (hr_on h u).trans (Iff.trans
    ⟨fun a => hr_split.mpr ⟨a,sep⟩,fun a => (hr_split.mp a).1⟩ (hr_dy_frame h u).symm)

#print axioms hr_frame
#print axioms hr_dy_frame
#print axioms hr_hit_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
