import ReturnReflexGauge
import ReturnExposureOutput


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

/-- Every calibrated pair can serve as the single reference. -/
theorem rf_any (h : ev_input Q e o) (shared : ev_shared Q)
    (cal : ∀ z, Radial Q e z → ev_link Q e b z b → z=e) : rf_gauge Q e b := by
  obtain ⟨f,st⟩ := ev_forward h
  have p := st.1.spine
  have ab : Abelian Q e f := ev_commute p h.2.2.2
  obtain ⟨_,base⟩ := ev_total_area p ab e b
  refine ⟨cal,?_⟩
  intro x y
  obtain ⟨_,target⟩ := ev_total_area p ab x y
  obtain ⟨_,ra,quot,_⟩ := p.divide_right (ev_factor p base)
    (ev_live_area p ab cal base) (ev_factor p target)
  obtain ⟨_,m,v⟩ := ev_range p ab ra
  obtain ⟨_,mi⟩ := m.1 e
  obtain ⟨_,mj⟩ := m.1 f
  obtain ⟨_,mb⟩ := m.1 b
  obtain ⟨_,d,effect⟩ := shared _ m
  obtain ⟨_,de⟩ := d.total e
  obtain ⟨_,db⟩ := d.total b
  have ar := (ev_measure_iff p ab m mi mj).mp v
  have out := ev_area_map p ab m mi mj ar mi mb base (ab quot)
  exact ⟨_,_,_,d,de,db,ev_trans ((ev_area p ab target out).mpr rfl) (effect mi mb de db)⟩

theorem rf_law_iff : rf_law Q e o ↔ ev_law Q e o := by
  constructor
  · intro h
    obtain ⟨g,all⟩ := rf_forward h
    exact ⟨(ev_single_iff.mpr g).1,g.2.2.2,ev_local_of all⟩
  intro h
  obtain ⟨g,all⟩ := ev_full h
  obtain ⟨b,cal⟩ := h.2.1
  exact ⟨g.1,g.2.1,b,rf_any g all cal⟩

theorem rf_old : rf_law Q e o ↔ Thin Q ∧ ∃ M, gr_return Q e o M :=
  rf_law_iff.trans ev_return

theorem rf_grow (h : ev_input Q e o) :
    rf_law Q e o ↔ ∀ S : X → Prop, Batch S → (∃ x, S x) →
      ∃ T, cl_larger (ev_kernel Q e) S T := by
  apply Iff.trans _ (ev_extension h)
  exact ⟨fun s => ev_local_of (rf_forward s).2,
    fun s => rf_law_iff.mpr ⟨(ev_single_iff.mpr h).1,h.2.2.2,s⟩⟩

#print axioms rf_any
#print axioms rf_law_iff
#print axioms rf_old
#print axioms rf_grow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
