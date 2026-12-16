import ReturnExposureUndo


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

/-- Reverse the observed change itself. This construction uses no
    scheduled stopping rule or signed table as a starting point. -/
theorem ev_other (h : ev_input Q e o) :
    Agree (ev_partner Q e) (Dual Q e false) := by
  obtain ⟨f,st⟩ := ev_forward h
  have p := st.1.spine
  have ab : Abelian Q e f := ev_commute p h.2.2.2
  have vol (x y z : X) : ev_kernel Q e x y z ↔ NativeIncidenceDiagram.Volume Q e f x y z :=
    (ev_recorded st x y z).trans (recorded_volume st x y z)
  intro x y z
  apply Iff.trans _ ((signed_equations p st.from_contact ab false).2 x y z)
  constructor
  · rintro ⟨r,zero,w,sum,back⟩
    obtain ⟨d,_,v,_⟩ := ev_labels h w y
    exact ⟨r,zero,w,(p.incidence.intrinsic_sum p.moves _ _ _).mpr sum,d,
     (vol w y d).mp v,(ev_undo_iff p ab (ev_relay_pull p st.from_contact ab w y) v).mp back⟩
  rintro ⟨r,zero,w,sum,d,v,inv⟩
  exact ⟨r,zero,w,(p.incidence.intrinsic_sum p.moves _ _ _).mp sum,
    (ev_undo_iff p ab (ev_relay_pull p st.from_contact ab w y) ((vol w y d).mpr v)).mpr inv⟩

theorem ev_signed (h : ev_law Q e o) :
    ev_shared Q ∧ Agree (ev_kernel Q e) (Dual Q e true) ∧
      Agree (ev_partner Q e) (Dual Q e false) ∧
      ∀ x y, AxisValue Q e (ev_kernel Q e x y) ∧ AxisValue Q e (ev_partner Q e x y) := by
  obtain ⟨sm,pos,l⟩ := ev_direct h
  have g := (ev_full h).1
  have neg := ev_other g
  obtain ⟨_,st⟩ := ev_forward g
  have p := st.1.spine
  refine ⟨sm,pos,neg,?_⟩
  intro x y
  obtain ⟨z,rz,v,u⟩ := dual_value p st.from_contact (ev_commute p g.2.2.2) false x y
  exact ⟨l x y,z,rz,(neg _ _ _).mpr v,fun w t => u w ((neg _ _ _).mp t)⟩

theorem ev_partner_agrees (h : ev_input Q e o) :
    Agree (ev_partner Q e) (sh_table (ev_kernel Q e)) :=
  fun x y z => (ev_other h x y z).trans (ev_dual h x y z).symm

theorem ev_response_both (h : ev_law Q e o) :
    uf_reply Q e o (ev_kernel Q e) (ev_partner Q e) :=
  (pj_select (ev_law_iff.mp h)).mpr ⟨ev_formula (ev_full h).1,ev_other (ev_full h).1⟩

#print axioms ev_other
#print axioms ev_signed
#print axioms ev_partner_agrees
#print axioms ev_response_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
