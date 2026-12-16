import ReturnOrbitDetect
import ReturnOrbitFactor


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

/-- Exchange either table for the one incidence graph. -/
theorem ro_iff (r : ReturnsAt K e f o) :
    ro_law (Links K) ↔ cl_full K := ⟨ro_full r,ro_invariant r⟩

theorem ro_exact : cl_datum K ↔ WholeComparison K ∧ ro_law (Links K) := by
  refine cl_exact.trans ⟨?_,?_⟩
  · rintro ⟨g,h⟩
    obtain ⟨_,_,_,r⟩ := comparison_one.mp g
    exact ⟨g,ro_invariant r h⟩
  rintro ⟨g,h⟩
  obtain ⟨_,_,_,r⟩ := comparison_one.mp g
  exact ⟨g,ro_full r h⟩

theorem ro_pair_move (s : Equivalent Q D) (m : sc_pair Q M N) : sc_pair D M N := by
  have move {U} (h : LineMotion Q U) : LineMotion D U :=
    ⟨h.1,h.2.1,fun a b => (aligned_change s b _).symm.trans ((h.2.2 a b).trans
      (aligned_change s b _))⟩
  exact ⟨move m.1,move m.2.1,fun a b =>
    (s _ _).symm.trans ((m.2.2 a b).trans (s _ _))⟩

theorem ro_move (s : Equivalent Q D) (law : ro_law Q) : ro_law D :=
  fun S obs _ _ m => law S (fun _ _ p => obs _ _ (ro_pair_move s p))
    _ _ (ro_pair_move s.reverse m)

theorem ro_binary :
    sc_datum Q ↔ (∃ e f o, Start Q e f o) ∧ ro_law Q := by
  constructor
  · intro g
    obtain ⟨e,o,t⟩ := g
    obtain ⟨f,st,_⟩ := sc_recover.mp t
    obtain ⟨_,s,h⟩ := sc_iff.mp ⟨e,o,t⟩
    exact ⟨⟨e,f,o,st⟩,ro_move s.reverse (ro_exact.mp h).2⟩
  rintro ⟨⟨e,f,o,st⟩,law⟩
  obtain ⟨r,s,_⟩ := sx_dual st
  exact sc_iff.mpr ⟨_,s,ro_exact.mpr ⟨datum_full r.datum,ro_move s law⟩⟩

theorem ro_marked (st : Start Q e f o) : ro_law Q ↔ sc_cycle Q e o := by
  obtain ⟨r,s,_⟩ := sx_dual st
  refine Iff.trans ?_ (sc_marked st).symm
  exact (show ro_law Q ↔ ro_law (Links (Dual Q e true)) from
    ⟨ro_move s,ro_move s.reverse⟩).trans ((ro_iff r).trans ((cl_iff r).trans
      ((rl_history r).symm.trans (bn_move_round s _ _).symm)))

#print axioms ro_iff
#print axioms ro_exact
#print axioms ro_pair_move
#print axioms ro_move
#print axioms ro_binary
#print axioms ro_marked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
