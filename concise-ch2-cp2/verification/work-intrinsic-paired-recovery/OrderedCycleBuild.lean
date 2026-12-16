import OrderedBase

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

variable {C : polar_code_carrier Q e} {A : polar_code_carrier (Links K) e} {D : X → X → Prop}

/-- Keep the first axis point fixed and turn the second axis
    through all four powers of a phase. The final step lands on
    the original point even when a row has several representatives. -/
theorem ordered_cycle_build (r : ReturnsAt K e f o) (h : CentreRoots K) :
    ∃ (D : X → X → Prop) (w x y z t : X), Transport K D ∧ ¬ Origin (Links K) w ∧
      D w w ∧ D x y ∧ D y z ∧ D z t ∧ D t x ∧ ¬ SameRow (Links K) x z := by
  have p := r.spine
  obtain ⟨i,j,outputs⟩ := (Cycle.roots r).mpr h
  obtain ⟨adj,unit,neg⟩ := (Cycle.output_iff r).mp outputs
  obtain ⟨a,opp,ii,ai,ji,_⟩ := Cycle.product_cycle r adj unit neg
  have tr := (OrbitTest.rotation r (b:=i) ⟨j,adj,unit⟩).2
  have ge := p.row_zero (x:=e) (.inl rfl)
  have gf := p.incidence.mark p.origin
  obtain ⟨y,gy⟩ := p.incidence.make p.moves (zero_axis p.origin) adj.radial
  obtain ⟨z,gz⟩ := p.incidence.make p.moves (zero_axis p.origin) (product_axis ii)
  obtain ⟨t,gt⟩ := p.incidence.make p.moves (zero_axis p.origin) adj.1
  refine ⟨TurnSecond (Links K) e f i,e,f,y,z,t,tr,p.unit,
    ⟨_,_,_,ge,p.times_zero_left adj.radial,ge⟩,⟨_,_,_,gf,p.unit_left adj.radial,gy⟩,
    ⟨_,_,_,gy,ii,gz⟩,⟨_,_,_,gz,ai,gt⟩,⟨_,_,_,gt,ji,gf⟩,?_⟩
  intro same
  obtain rfl := (p.incidence.coords p.moves gf gz same).2
  exact p.not_two ⟨o,p.origin,opp⟩

#print axioms ordered_cycle_build
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
