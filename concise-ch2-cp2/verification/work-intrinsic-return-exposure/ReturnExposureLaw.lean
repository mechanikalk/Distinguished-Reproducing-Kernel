import ReturnExposureColumnTest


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

/-- Each separate pair can be matched on the same scale in both slots.
    No global scale, first return time or fixed direction is supplied. -/
def ev_law (Q : X → X → Prop) (e o : X) :=
  ev_site Q e o ∧ ev_unit Q e ∧ ev_local Q

theorem ev_full (h : ev_law Q e o) : ev_input Q e o ∧ ev_shared Q :=
  ⟨ev_recover h.1 h.2.1 (ev_local_focus h.2.2),(ev_uniform_iff h.1 h.2.1).mp h.2.2⟩

theorem ev_law_iff : ev_law Q e o ↔ pj_law Q e o := by
  constructor
  · intro g
    obtain ⟨h,t⟩ := ev_full g
    obtain ⟨a,b⟩ := ev_upper.mp h
    exact ⟨a,b,(ev_lower h).mp t⟩
  rintro ⟨base,bound,one⟩
  have h := ev_upper.mpr ⟨base,bound⟩
  exact ⟨(ev_single_iff.mpr h).1,h.2.2.2,ev_local_of ((ev_lower h).mpr one)⟩

theorem ev_focused : ev_law Q e o ↔ ev_site Q e o ∧ ev_focus Q ∧ ev_column_test Q e := by
  constructor
  · intro h
    exact ⟨h.1,ev_local_focus h.2.2,ev_column_of (ev_full h).1 h.2.2⟩
  rintro ⟨site,focus,b,pin,test⟩
  have cal : ev_unit Q e := ⟨b,pin⟩
  exact ⟨site,cal,ev_local_of (ev_column_shared (ev_recover site cal focus) ⟨b,pin,test⟩)⟩

theorem ev_return : ev_law Q e o ↔ Thin Q ∧ ∃ M, gr_return Q e o M :=
  ev_law_iff.trans pj_return

theorem ev_accepted (r : po_keep Q e o K) :
    ev_law Q e o ∧ Agree (ev_kernel Q e) K := by
  have g := pj_solution.mpr (show ∃ T, po_keep Q e o T from ⟨K,r⟩)
  have l := ev_law_iff.mpr g
  have u := ((pj_select g).mp (po_trial_return (po_keep_iff.mp r)).2.2).1
  exact ⟨l,fun x y z => (ev_formula (ev_full l).1 _ _ _).trans (u x y z).symm⟩

theorem ev_dual (h : ev_input Q e o) :
    Agree (sh_table (ev_kernel Q e)) (Dual Q e false) := by
  obtain ⟨⟨_,r⟩,all⟩ := ev_answers h
  obtain ⟨_,_,_,k,l⟩ := all _ r
  exact fun x y z => (sh_congr k x y z).symm.trans (l x y z)

theorem ev_response (h : ev_law Q e o) :
    uf_reply Q e o (ev_kernel Q e) (sh_table (ev_kernel Q e)) :=
  (pj_select (ev_law_iff.mp h)).mpr ⟨ev_formula (ev_full h).1,ev_dual (ev_full h).1⟩

/-- The forward proof can be checked separately from the equivalence
    with the earlier evaluation procedure. -/
theorem ev_direct (h : ev_law Q e o) :
    ev_shared Q ∧ Agree (ev_kernel Q e) (Dual Q e true) ∧
    ∀ x y, AxisValue Q e (ev_kernel Q e x y) := by
  obtain ⟨g,t⟩ := ev_full h
  exact ⟨t,ev_formula g,ev_labels g⟩

#print axioms ev_law
#print axioms ev_full
#print axioms ev_law_iff
#print axioms ev_focused
#print axioms ev_return
#print axioms ev_accepted
#print axioms ev_dual
#print axioms ev_response
#print axioms ev_direct
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
