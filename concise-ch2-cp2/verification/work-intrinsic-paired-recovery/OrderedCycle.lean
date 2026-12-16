import OrderedReverse
import OrderedCycleBuild
import OrderedProducts

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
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
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

/-- An unmarked condition on the original comparison table. A
    symmetry need only return one starting point after four steps
    while fixing one nonorigin point. -/
def ordered_cycle (K : X → X → X → Prop) :=
  ∃ (D : X → X → Prop) (w x y z t : X), Transport K D ∧ ¬ Origin (Links K) w ∧
    D w w ∧ D x y ∧ D y z ∧ D z t ∧ D t x ∧ ¬ SameRow (Links K) x z

theorem ordered_cycle_iff (r : ReturnsAt K e f o) : ordered_cycle K ↔ CentreRoots K := by
  refine ⟨?_,ordered_cycle_build r⟩
  rintro ⟨_,_,_,_,_,_,tr,nw,fixed,xy,yz,zt,tx,live⟩
  exact ordered_cycle_extract r tr nw fixed xy yz zt tx live

theorem ordered_cycle_products (r : ReturnsAt K e f o) :
    ordered_cycle K ↔ ∃ d, ordered_products r.spine d :=
  (ordered_cycle_iff r).trans (ordered_full r)

theorem ordered_cycle_thermal (r : ReturnsAt K e f o) :
    ordered_cycle K ↔ ∃ x y a b, K x y o ∧ Times (Links K) e f x y e ∧
      Temperature.Response K e f x 3 2 a ∧ Temperature.Response K e f y 3 2 b :=
  (ordered_cycle_iff r).trans (PolarThermal.polar_thermal_iff r)

/-- A single one-input word test is sufficient and necessary. -/
theorem ordered_cycle_local (r : ReturnsAt K e f o) :
    ordered_cycle K ↔ ∃ u, ordered_probe r.spine u :=
  (ordered_cycle_products r).trans (ordered_local r).symm

#print axioms ordered_cycle
#print axioms ordered_cycle_iff
#print axioms ordered_cycle_products
#print axioms ordered_cycle_thermal
#print axioms ordered_cycle_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
