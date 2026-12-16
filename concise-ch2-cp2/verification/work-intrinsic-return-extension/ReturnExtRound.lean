import ReturnExtConstruct
import ReturnExtHeat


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

variable {R S T U V : X → X → Prop}
variable {H : (X → X → Prop) → Prop}

/-- One common step is exactly the global temperature law. -/
theorem ex_thermal (r : ReturnsAt K e f o) :
    ex_once (Links K) ↔ ∀ x, ∃ w, Temperature.Response K e f x 3 2 w :=
  ⟨ex_heat r,fun h => ex_local (ex_from_heat r h)⟩

/-- When two equal steps are required, apply the test to the
    common motions themselves. Their norm factor is forced to
    the unit, leaving a genuine common midpoint on every arrow. -/
theorem ex_common (r : ReturnsAt K e f o) (h : ex_twice (Links K)) :
    mi_common (Links K) := by
  apply (mi_common_steps r).mpr
  have root : ∀ M, CentralMotion K M → ∃ T, CentralMotion K T ∧
      ∀ x y, M x y → ∃ z, T x z ∧ T z y := by
    apply (ordered_central_steps r).mpr
    apply ordered_central_local r
    intro M c a ea
    have ua := (ordered_central_read r c ea).1
    have m := (mi_central r).mpr c
    obtain ⟨_,_,_,_,b,g,⟨C,s,rfl⟩,ez,bz,ba⟩ := h M M m e a ea
    have eq := ex_lock r g ez bz (sc_join s s) ba ua
    subst b
    obtain ⟨t,et,ta⟩ := ba
    exact ⟨C,t,(mi_central r).mp s,et,ta⟩
  intro M m
  obtain ⟨T,t,all⟩ := root M ((mi_central r).mp m)
  exact ⟨T,(mi_central r).mpr t,all⟩

theorem ex_repeat (r : ReturnsAt K e f o) (h : ex_once (Links K))
    (s : mi_common (Links K)) : ex_twice (Links K) := by
  intro M N m x y xy
  obtain ⟨U,V,D,z,b,g,d,xz,bz,by'⟩ := h M N m _ _ xy
  obtain ⟨T,t,step⟩ := (mi_common_steps r).mp s D d
  exact ⟨U,V,_,z,b,g,⟨T,t,rfl⟩,xz,bz,step b y by'⟩

theorem ex_split (r : ReturnsAt K e f o) :
    ex_twice (Links K) ↔ ex_once (Links K) ∧ mi_common (Links K) :=
  ⟨fun h => ⟨ex_forget h,ex_common r h⟩,fun h => ex_repeat r h.1 h.2⟩

#print axioms ex_thermal
#print axioms ex_common
#print axioms ex_repeat
#print axioms ex_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
