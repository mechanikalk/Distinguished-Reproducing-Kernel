import ReturnReflexSigned
import ReturnReflexComparison
import ReturnReflexEquivalence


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

/-- An arbitrary comparison, one test at the unit, and an arbitrary
    admissible response. All are simultaneous, including singular maps. -/
theorem rf_rigid (h : rf_law Q e o) :
    (∃ b, rf_standard Q (ev_link Q) e b) ∧
    (∀ b R, rf_standard Q R e b →
      rf_gauge Q e b ∧ (∀ x y u v, R x y u v ↔ ev_link Q x y u v) ∧
      ∀ M, rf_pull Q M e b ↔ ev_pull Q M) ∧
    (∀ A, rf_exact Q A → ∀ x y, (Q x y ↔ rf_silent_image Q (A x y)) ∧ ev_pull Q (A x y) ∧
      ∀ w k u v, A x y w u → A y x k v → SameProbes Q u k w v) ∧
    ∀ K L, rf_observe Q e K L ↔ Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  obtain ⟨g,all⟩ := rf_forward h
  obtain ⟨_,st⟩ := ev_forward g
  have p := st.1.spine
  obtain ⟨_,pin⟩ := g.2.2.2
  refine ⟨⟨_,rf_standard_of p pin⟩,?_,?_,fun _ _ => rf_seen g⟩
  · intro b R r
    have cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e :=
      fun z rz t => r.2.2.2.2.2 z rz (rf_least r t)
    exact ⟨rf_any g all cal,fun _ _ _ _ => rf_comparison p r,fun _ => rf_pull_iff p cal⟩
  intro A r x y
  refine ⟨rf_edges g r,?_⟩
  have r := (rf_conditions g).mp r
  exact ⟨rf_map p st.from_contact r x y,fun _ _ _ _ u v =>
    rf_all_probes p st.from_contact r u v⟩

theorem rf_judgment (h : ev_input Q e o) (r : rf_standard Q B e b) :
    (∀ {k i j}, M w i → M k j → B z k i j) ↔ rf_reproduce Q M w z := by
  obtain ⟨_,st⟩ := ev_forward h
  exact ⟨fun g _ _ _ i j => (rf_comparison st.1.spine r).mp (g i j),
    fun g _ _ _ i j => (rf_comparison st.1.spine r).mpr (g i j)⟩

#print axioms rf_rigid
#print axioms rf_judgment
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
