import ReturnGrowReturn
import ReturnGrowDilateCarry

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


variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {E O : Y}
variable {N' : Y → Y → Prop} {u' v' w' : Y}

variable {L' : Y → Y → Y → Prop}

/-- The previous criterion on the unmarked incidence table,
    now using the growth condition. -/
theorem gr_unmarked : (∃ e o M, gr_return Q e o M) ↔
    ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e) :=
  (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => gr_exact).trans ex_unmarked

/-- Two complete compact tables are equivalent through a total onto
    correspondence precisely when their binary incidences are. There
    is no matching of marks or numerical input in this statement. -/
theorem gr_tables (h : ir_table K) (k : ir_table L') :
    (∃ G, Bridge (Links K) (Links L') G) ↔
    ∃ H : X → Y → Prop, (∀ x, ∃ u, H x u) ∧ (∀ u, ∃ x, H x u) ∧ ir_carry H K L' := by
  constructor
  · rintro ⟨G,d⟩
    obtain ⟨e,o,b,c,a⟩ := h
    obtain ⟨E,O,t,r,s⟩ := k
    obtain ⟨M,m⟩ := ex_marked.mpr ⟨b,c⟩
    obtain ⟨N,n⟩ := ex_marked.mpr ⟨t,r⟩
    obtain ⟨H,p,_,_,v⟩ := (gr_dilate_unique m n).mp ⟨G,d⟩
    exact ⟨H,p.left,p.right,fun {x y z u v' w} xu yv zw =>
      (a x y z).trans ((v true xu yv zw).trans (s u v' w).symm)⟩
  rintro ⟨H,l,r,u⟩
  have d : Bridge (fun _ _ => True) (fun _ _ => True) H :=
    ⟨l,r,fun _ _ => Iff.rfl⟩
  exact ⟨H,l,r,fun a b => ir_links_map d u a b⟩

#print axioms gr_unmarked
#print axioms gr_tables
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
