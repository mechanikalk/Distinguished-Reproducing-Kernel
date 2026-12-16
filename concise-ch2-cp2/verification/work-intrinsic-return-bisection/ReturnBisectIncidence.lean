import ReturnBisectBridge
import ReturnBisectUnit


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

/-- Use just the input relation. Infer the compact side using loop
    incidence and allow any admissible unit on the original names. -/
def dy_incidence (Q : X → X → Prop) : Prop :=
  ∃ a o, DistinctAxis Q a ∧ po_unit_row Q a ∧
    Origin (po_core Q) o ∧ dy_law (po_core Q) a o

/-- Changing the distinguished unit along its orbit leaves the result
    unchanged. This also works if the original input was reciprocal. -/
theorem dy_on (h : rf_solution Q e K L) : dy_intrinsic K ↔ dy_incidence Q := by
  have t := ev_solution_iff.mp (rf_solution_iff.mp h)
  have d := ex_equiv (po_outputs t).1
  have q := po_equivalence.mpr ⟨e,K,L,t⟩
  have ax : DistinctAxis (po_core Q) e := (po_pin q e).mpr h.1
  have bx : DistinctAxis (Links K) e := (rf_again h).1.1
  have unit := ((rf_selection (rf_exist.mpr ⟨e,K,L,h⟩)).mp h).2.1
  apply (dy_unmark h).trans
  constructor
  · rintro ⟨o,z,law⟩
    exact ⟨e,o,h.1,unit,(d.origin rfl).mpr z,dy_law_forward bx ax d.flip rfl rfl law⟩
  rintro ⟨a,o,aa,u,z,law⟩
  obtain ⟨G,g,ae⟩ := ((po_orbit q).2 a e u).mp unit
  have k := po_core_map g
  obtain ⟨y,oy⟩ := k.left o
  have w := dy_law_forward ((po_pin q a).mpr aa) ax k ae oy law
  exact ⟨y,(d.origin rfl).mp ((k.origin oy).mp z),dy_law_forward ax bx d rfl rfl w⟩

theorem dy_either (h : rf_solution Q e K L) :
    (dy_incidence (Links K) ↔ dy_incidence Q) ∧
    (dy_incidence (Links L) ↔ dy_incidence Q) :=
  ⟨(dy_on (rf_again h).1).symm.trans (dy_on h),
   (dy_on (rf_again h).2.1).symm.trans (dy_on h)⟩

#print axioms dy_incidence
#print axioms dy_on
#print axioms dy_either
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
