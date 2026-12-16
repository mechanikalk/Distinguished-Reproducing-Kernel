import ReturnParallelLabRead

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

/-- The distinguishing motion and the product trial still use one
and the same pair. The displacement and its contact reading are
taken from the forward experiment. -/
def pmx_datum (Q : X → X → Prop) :=
  ∃ e o M, pmx_base Q e o M ∧ rg_recur Q M ∧
    ∃ P J i j t, pmv_pair Q P J ∧ P e i ∧ J j e ∧ Q i t ∧ ¬ Q j t ∧
    ∀ A B, pmv_pair Q A B →
      let T := fun x y => ∃ z, B z x ∧ P z y
      ∃ u v t, Chain T A e u ∧ Chain A T e v ∧ Q u t ∧ Q v t

theorem pmx_marked :
    (pmx_base Q e o M ∧ rg_recur Q M ∧
      ∃ P J i j t, pmv_pair Q P J ∧ P e i ∧ J j e ∧ Q i t ∧ ¬ Q j t) ↔
    cpx_base Q e o M ∧ rg_recur Q M := by
  constructor
  · rintro ⟨h,r,_,_,_,_,_,p,ei,je,it,jt⟩
    exact ⟨(pmx_read h p ei je it jt).1,r⟩
  rintro ⟨h,r⟩
  exact ⟨pmx_restore h,r,cpx_witness h r⟩

theorem pmx_contact_iff : pmx_datum Q ↔ cpx_datum Q := by
  constructor
  · rintro ⟨e,o,M,h,r,P,J,i,j,t,p,ei,je,it,jt,test⟩
    exact ⟨e,o,M,(pmx_read h p ei je it jt).1,r,P,J,i,j,t,p,ei,je,it,jt,test⟩
  rintro ⟨e,o,M,h,r,test⟩
  exact ⟨e,o,M,pmx_restore h,r,test⟩

theorem pmx_exact : pmx_datum Q ↔ rdr_datum Q :=
  pmx_contact_iff.trans cpx_exact

theorem pmx_solution : pmx_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K) :=
  pmx_contact_iff.trans cpx_solution

theorem pmx_equation {L : X → X → X → Prop} :
    rf_solution Q e K L ↔
      (pmx_datum Q ∧ ∃ o M, pmx_base Q e o M ∧ rg_recur Q M ∧
        ∃ P J i j t, pmv_pair Q P J ∧ P e i ∧ J j e ∧ Q i t ∧ ¬ Q j t) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  apply cpx_equation.trans
  apply and_congr _ Iff.rfl
  apply and_congr pmx_contact_iff.symm
  constructor
  · rintro ⟨o,M,h⟩
    exact ⟨o,M,pmx_marked.mpr h⟩
  rintro ⟨o,M,h⟩
  exact ⟨o,M,pmx_marked.mp h⟩

theorem pmx_all (h : pmx_datum Q) (p : pmx_map Q P) : Generation.Parallel Q P := by
  obtain ⟨_,_,_,v,_,_,_,_,_,_,k,ei,je,it,jt,_⟩ := h
  exact (pmx_read v k ei je it jt).2 P p


#print axioms pmx_datum
#print axioms pmx_marked
#print axioms pmx_contact_iff
#print axioms pmx_exact
#print axioms pmx_solution
#print axioms pmx_equation
#print axioms pmx_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
