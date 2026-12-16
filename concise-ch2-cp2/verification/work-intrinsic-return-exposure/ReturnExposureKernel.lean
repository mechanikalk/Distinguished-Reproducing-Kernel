import ReturnExposureSite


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

theorem ev_single_of (p : Spine Q e f o) (ab : Abelian Q e f) : ev_single Q := by
  intro M m
  obtain ⟨_,_,⟨_,d,_,act⟩,_⟩ := ev_uniform p ab m
  exact ⟨_,d,act⟩

theorem ev_single_iff : (ev_site Q e o ∧ ev_unit Q e ∧ ev_single Q) ↔ ev_input Q e o := by
  refine ⟨fun h => ev_recover h.1 h.2.1 (ev_single_focus h.2.2),?_⟩
  intro h
  obtain ⟨_,st⟩ := ev_forward h
  have p := st.1.spine
  exact ⟨ev_site_of st,h.2.2.2,ev_single_of p (ev_commute p h.2.2.2)⟩

/-- Read the update on all ordered pairs with one common scale.
    No choice of second mark occurs in the reading. -/
theorem ev_recorded (st : Start Q e f o) : Agree (ev_kernel Q e) (Recorded Q e f) := by
  have p := st.1.spine
  have anc := st.from_contact
  have ab : Abelian Q e f := (commute_abelian p).mp st.2.1
  intro x y z
  have m := ev_relay_pull p anc ab x y
  constructor
  · intro v
    obtain ⟨i,mi⟩ := m.1 e
    obtain ⟨j,mj⟩ := m.1 f
    exact ⟨i,j,(ev_relay_iff p anc).mp mi,(ev_relay_iff p anc).mp mj,
      (generated_area p st.2.1 i j z).mpr ((ev_measure_iff p ab m mi mj).mp v)⟩
  rintro ⟨i,j,mi,mj,r⟩
  exact (ev_measure_iff p ab m ((ev_relay_iff p anc).mpr mi)
    ((ev_relay_iff p anc).mpr mj)).mpr ((generated_area p st.2.1 i j z).mp r)

theorem ev_formula (h : ev_input Q e o) : Agree (ev_kernel Q e) (Dual Q e true) := by
  obtain ⟨_,st⟩ := ev_forward h
  exact fun x y z => (ev_recorded st x y z).trans (recorded_dual st x y z)

theorem ev_labels (h : ev_input Q e o) (x y : X) : AxisValue Q e (ev_kernel Q e x y) := by
  obtain ⟨_,st⟩ := ev_forward h
  have p := st.1.spine
  have ab : Abelian Q e _ := ev_commute p h.2.2.2
  exact ev_uniform p ab (ev_relay_pull p st.from_contact ab x y)

/-- Every old comparison is reproduced by the measurement,
    including the previously prescribed stopping rule's output. -/
theorem ev_answers (h : ev_input Q e o) :
    (∃ K, FullReply (kp_seed Q e o) K) ∧
    ∀ K, FullReply (kp_seed Q e o) K →
      Equivalent Q (Links K) ∧ WholeComparison K ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      Agree K (ev_kernel Q e) ∧ Agree (sh_table K) (Dual Q e false) := by
  obtain ⟨g,b⟩ := ev_upper.mp h
  obtain ⟨k,t⟩ := pj_formulas g b
  refine ⟨k,?_⟩
  intro M m
  obtain ⟨r,w,a,u,v⟩ := t M m
  exact ⟨r,w,a,fun x y z => (u x y z).trans (ev_formula h x y z).symm,v⟩

#print axioms ev_single_of
#print axioms ev_single_iff
#print axioms ev_recorded
#print axioms ev_formula
#print axioms ev_labels
#print axioms ev_answers
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
