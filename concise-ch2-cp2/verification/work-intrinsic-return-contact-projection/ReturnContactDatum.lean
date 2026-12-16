import ReturnContactCycle

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- A marked displacement, forward turns on the contacts of e,
and one distinguishing pair whose two product orders have a common
positive comparison. The same pair is used in every test. -/
def cpx_datum (Q : X → X → Prop) :=
  ∃ e o M, cpx_base Q e o M ∧ rg_recur Q M ∧
    ∃ P J i j t, pmv_pair Q P J ∧ P e i ∧ J j e ∧ Q i t ∧ ¬ Q j t ∧
    ∀ A B, pmv_pair Q A B →
      let T := fun x y => ∃ z, B z x ∧ P z y
      ∃ u v t, Chain T A e u ∧ Chain A T e v ∧ Q u t ∧ Q v t

theorem cpx_exact : cpx_datum Q ↔ rdr_datum Q := by
  constructor
  · rintro ⟨e,o,M,h,r,P,J,i,j,t,p,ei,je,it,jt,test⟩
    exact (cpx_cycle h r p ei je it jt).mpr test
  intro s
  obtain ⟨e,o,M,v,r⟩ := s.2
  have h := cpx_restore v
  obtain ⟨P,J,i,j,t,p,ei,je,it,jt⟩ := cpx_witness h r
  exact ⟨e,o,M,h,r,P,J,i,j,t,p,ei,je,it,jt,(cpx_cycle h r p ei je it jt).mp s⟩

theorem cpx_solution : cpx_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K) :=
  cpx_exact.trans rdr_solution

theorem cpx_equation {L : X → X → X → Prop} :
    rf_solution Q e K L ↔
      (cpx_datum Q ∧ ∃ o M, cpx_base Q e o M ∧ rg_recur Q M) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  apply rdr_equation.trans
  apply and_congr _ Iff.rfl
  constructor
  · rintro ⟨test,o,M,h,r⟩
    exact ⟨cpx_exact.mpr ⟨test,e,o,M,h,r⟩,o,M,cpx_restore h,r⟩
  rintro ⟨ok,o,M,h,r⟩
  exact ⟨(cpx_exact.mp ok).1,o,M,cpx_read h,r⟩

#print axioms cpx_datum
#print axioms cpx_exact
#print axioms cpx_solution
#print axioms cpx_equation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
