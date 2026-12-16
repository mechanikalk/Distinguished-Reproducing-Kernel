import ObservedGrowth
import ObservedNearEntry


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

local notation "L" => Links K

/-- Running the second coordinate against itself names the clock
    output at (e,e). Only one occupied cell anywhere is needed. -/
theorem ob_diagonal (g : OrbitEquation K e f o) (pop : Seed.Populated K) :
    ∃ t, K e e t := by
  obtain ⟨_,_,_,_,_,h,t,_,tick,stop,_,path⟩ := g.productive.mp pop
  obtain ⟨x,_,pair,_⟩ := id tick
  have addr : Address K e e := ⟨x,pair⟩
  refine ⟨t,(g.read _ _ _).mpr ⟨addr,addr,h,t,h,tick,stop,tick,?_⟩⟩
  intro P init step
  exact path (fun _ y => P y y) init (fun _ y _ v prev _ b => step y y v v prev b b)

/-- If the scan did not consume a step, its final family would
    be the original one. Then the initial state already passes the
    stopping test and the unit reproduces itself. -/
theorem ob_motion (g : OrbitEquation K e f o) (pop : Seed.Populated K) :
    K e e e ∨ ∃ z, Origin L z := by
  obtain ⟨_,_,_,_,_,h,_,_,tick,⟨_,F,_,scan,fin,_⟩,_⟩ := g.productive.mp pop
  have cases := scan (fun G _ _ => G=Transport K ∨ ∃ z, Origin L z)
    (.inl rfl) (by
      rintro _ _ _ _ _ _ _ ⟨_,_,_,_,_,turn,_⟩ _
      obtain ⟨z,zero,_⟩ := turn.2.1
      exact .inr ⟨z,zero⟩)
  rcases cases with eq|found
  · subst F
    have stop : JointStop K e f o e :=
      ⟨e,Transport K,o,fun _ init _ => init,fin,fun _ => Iff.rfl⟩
    obtain ⟨x,_,pair,_⟩ := id tick
    have addr : Address K e e := ⟨x,pair⟩
    exact .inl ((g.read _ _ _).mpr
      ⟨addr,addr,h,e,h,tick,stop,tick,fun _ init _ => init⟩)
  exact .inr found

/-- Only the unit diagonal needs to exclude the old point.
    Both nontriviality and the location of the silent point follow. -/
theorem ob_silent (g : OrbitEquation K e f o) (ax : pp_axis K e o)
    (pop : Seed.Populated K) (miss : ¬ K e e e) :
    (∃ a b : X, a≠b) ∧ Origin L o ∧ ¬ Origin L e ∧ e≠o := by
  obtain ⟨t,ee⟩ := ob_diagonal g pop
  have many : ∃ a b : X, a≠b := ⟨t,e,fun eq => miss (eq ▸ ee)⟩
  have ne := se_active g ax many
  obtain ⟨z,hz⟩ := (ob_motion g pop).resolve_left miss
  have zo := (pp_cover ax z ⟨z,zero_axis hz,fun _ => Iff.rfl⟩).resolve_right
    (fun p => p.live ne hz)
  have ho : Origin L o := zo ▸ hz
  exact ⟨many,ho,ne,fun eq => ne (eq.symm ▸ ho)⟩

theorem ob_missed (r : ReturnsAt K e f o) : ¬ K e e e :=
  ob_strict (ob_start r.2 (pp_axis_of r) (fun z _ => r.rawOrient z)
    (px_many (px_cross_of_return r))) e

/-- The orientation of the first neighborhood is read entirely by
    local probes. Neither a global symmetry, an incident edge, nor
    any mark with a known silent row appears among these tests. -/
def ob_tests (K : X → X → X → Prop) (e f o : X) :=
  OrbitEquation K e f o ∧ lg_repeat K e o ∧ ¬ K e e e ∧
    on_vertical K e f o ∧
    ∀ x, Links K e x → ∃ a b, Aligned (Links K) a x ∧ on_single K e f a b

theorem ob_recover (test : ob_tests K e f o) (occ : ∀ x, ob_occurs K x) :
    Origin L o ∧ e≠o ∧ ∃ i, Partner K f i ∧ pp_input K e i o := by
  obtain ⟨g,rep,miss,vt,localTest⟩ := test
  obtain ⟨many,ho,_,ne⟩ := ob_silent g (se_axis g rep) (ob_active (occ e)) miss
  have near := on_single_near g ho (lg_cover rep) vt localTest
  exact ⟨ho,ne,ob_select g rep near many occ⟩

#print axioms ob_diagonal
#print axioms ob_motion
#print axioms ob_silent
#print axioms ob_missed
#print axioms ob_tests
#print axioms ob_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
