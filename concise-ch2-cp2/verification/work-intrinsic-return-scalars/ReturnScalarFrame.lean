import ReturnScalarBase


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

/-- A compact presentation of a marked table. It can use a different
    point type to allow repeated names for off-axis rows. -/
def cx_frame (K : X → X → X → Prop) (e : X) (R : Y → Y → Prop) (E F O : Y) :=
  rf_law R E O ∧ Start R E F O ∧ ∃ G, Bridge (Links K) R G ∧ G e E

/-- The compact incidence is read directly from the first table even if
    the original solution was observed through the opposite incidence. -/
theorem cx_source (h : rf_solution Q e K L) :
    ∃ (Y : Type) (R : Y → Y → Prop) (E F O : Y), cx_frame K e R E F O := by
  have v := (po_outputs (ev_solution_iff.mp (rf_solution_iff.mp h))).1
  obtain ⟨_,Y,R,G,E,O,A,b,ea,law,a,_⟩ := h
  have g := (rf_forward law).1
  obtain ⟨f,st⟩ := ev_forward g
  obtain ⟨_,_,ret⟩ := rf_old.mp law
  have d := po_focus ret (b.imp id (rf_side g a).mp)
  exact ⟨Y,R,E,f,O,law,st,G,⟨d.left,d.right,fun i j => (v _ _).symm.trans (d.edge i j)⟩,ea⟩

/-- The marked law on the original names requires just weak row
    separation and the loop-free polarity, once a solution exists. -/
theorem cx_native (h : rf_solution Q e K L) :
    (∃ o, rf_law Q e o) ↔ Thin Q ∧ ∀ x, ¬ Q x x := by
  constructor
  · rintro ⟨_,law⟩
    obtain ⟨thin,_,g⟩ := rf_old.mp law
    exact ⟨thin,uf_clean g⟩
  rintro ⟨thin,free⟩
  obtain ⟨_,u,_⟩ := (rf_selection (rf_exist.mpr ⟨_,_,_,h⟩)).mp h
  have opp := u.resolve_left (free e)
  have d : Bridge (po_core Q) Q Eq := by
    refine ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,?_⟩
    intro x y i j xi yj
    cases xi
    cases yj
    exact ⟨fun z => z.elim And.left (fun ⟨_,t,tt⟩ => False.elim (free t tt)),
      fun xy => .inl ⟨xy,e,opp⟩⟩
  obtain ⟨_,o,_,m,_⟩ := po_sound (ev_solution_iff.mp (rf_solution_iff.mp h))
  have g := gr_exact.mpr (ex_transport (gr_exact.mp m) d rfl rfl h.1)
  exact ⟨o,rf_old.mpr ⟨thin,_,g⟩⟩

theorem cx_raw (h : rf_solution Q e K L) :
    (∃ f o, Start Q e f o) ↔ Thin Q ∧ ∀ x, ¬ Q x x := by
  constructor
  · rintro ⟨f,o,st⟩
    have ab : Abelian Q e f := ev_commute st.1.spine (ev_start.mpr ⟨_,st⟩).2.2.2
    exact ⟨(sc_base_of st).2.1,prc_free st.1.spine st.from_contact ab⟩
  intro s
  obtain ⟨o,law⟩ := (cx_native h).mpr s
  obtain ⟨f,st⟩ := ev_forward (rf_forward law).1
  exact ⟨f,o,st⟩

/-- Reading the compact table resolves polarity. The only condition for
    using its own names as the frame is weak row separation. -/
theorem cx_frame_self (h : rf_solution Q e K L) :
    (∃ f o, cx_frame K e (Links K) e f o) ↔ Thin (Links K) := by
  constructor
  · rintro ⟨_,_,law,_⟩
    exact (rf_old.mp law).1
  intro thin
  have v := ev_solution_iff.mp (rf_solution_iff.mp h)
  obtain ⟨_,_,_,m,_⟩ := po_sound v
  have clean : ∀ x, ¬ Links K x x := fun x k =>
    uf_clean m x (((po_outputs v).1 x x).mpr k)
  obtain ⟨o,law⟩ := (cx_native (rf_again h).1).mpr ⟨thin,clean⟩
  obtain ⟨f,st⟩ := ev_forward (rf_forward law).1
  exact ⟨f,o,law,st,Eq,bridge_identity _,rfl⟩

#print axioms cx_frame
#print axioms cx_source
#print axioms cx_native
#print axioms cx_raw
#print axioms cx_frame_self
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
