import ReturnKeepRead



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


variable {L A B : X → X → X → Prop}


/-- A new productive trial may choose its own auxiliary direction.
    Addressability uses only its axis orbit and the known geometry. -/
theorem kp_rebase (d : DualTests (Links K) e f o) (w : Trial K e j o)
    (s : Productive K e j o) : Start (Links K) e j o := by
  have p := d.1.geometry.spine
  obtain ⟨D,t,ef,_,_⟩ := w.2.2.2.2
  have b := Transport.links t
  have n : ¬ Origin (Links K) j := fun z => p.unit ((b.origin ef).mpr z)
  obtain ⟨_,m,me⟩ := s.slides
  have lo := m.along me
  have cross : ¬ Aligned (Links K) j e :=
    fun k => p.own_probe p.unit ((p.aligned_probe n p.unit k _ _).mp lo)
  have joint (x y : X) (l : Same (Links K) e x y) (r : Same (Links K) j x y) :=
    p.separates n p.unit cross r l
  have addr (x : X) : Address K e x := by
    obtain ⟨_,_,g,_⟩ := pair_value p x e
    exact ⟨_,(axis_pairing p w.2.2.1 x e _).mpr g⟩
  have g := (w.site p.unit p.thin joint m me addr).spine m me p.unit
  exact dual_tests_start.mp ⟨plane_tests (spine_geometry g d.1.geometry.anchor),d.2⟩

#print axioms kp_rebase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
