import ReturnArithmeticRegister
import ReturnRowModels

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
theorem au_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      au_solution Q e K L ∧ pure_record K (pure_record L (Concise.ContactInput.rows Q)) := by
  obtain ⟨X,Q,e,K,L,_,s,_⟩ := rw_exists
  have h := (rw_answer_iff.mp ⟨e,K,L,s⟩).1
  obtain ⟨a,U,V,p⟩ := au_iff.mp h
  exact ⟨X,Q,a,U,V,p,(au_both p).mpr h⟩

theorem au_recorded {Z : Prop} :
    (∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      au_solution Q e K L ∧ pure_record K (pure_record L Z)) ↔ Z := by
  constructor
  · rintro ⟨_,_,_,_,_,s,r⟩
    exact (au_both s).mp r
  intro z
  obtain ⟨X,Q,e,K,L,s,_⟩ := au_exists
  exact ⟨X,Q,e,K,L,s,(au_both s).mpr z⟩

theorem au_alias :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      au_solution Q e K L ∧ pure_record K (pure_record L (Concise.ContactInput.rows Q)) ∧
      (∀ b z N, ¬ sgl_frame Q b z N) ∧ ∀ b U V, ¬ rf_solution Q b U V := by
  obtain ⟨X,Q,_,_,_,_,_,_,_,_,_,h,_,_,_,bad,no⟩ := rw_alias
  obtain ⟨a,K,L,s⟩ := au_iff.mp h
  exact ⟨X,Q,a,K,L,s,(au_both s).mpr h,bad,no⟩

theorem au_failure :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (M D : X → X → Prop),
      ls_partial Q e o f M D ∧ rw_indexed Q ∧ (∃ P, op_phase Q e P) ∧
      ¬ Concise.ContactInput.rows Q ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop), Bridge Q R F →
        ¬ Concise.ContactInput.rows R ∧ ∀ a U V, ¬ au_solution R a U V) ∧
      ∃ (x y : Nat → X) (S : Nat → X → Prop),
      x 0 = o ∧ (∀ n, M (x n) (x (n+1))) ∧
      (∀ j n, x j = x n → j=n) ∧ (∀ j n, y j = y n → j=n) ∧
      (∀ j n, x j ≠ y n) ∧ (∀ j n, Q (x j) (y n) ↔ j=n+1) ∧
      (∀ n z, S n z ↔ ∃ j, j ≤ n ∧ (z=x j ∨ z=y j)) ∧
      ∀ n, (∀ z, S n z → S (n+1) z) ∧
        (∀ z, (S (n+1) z ∧ ¬ S n z) ↔ z=x (n+1) ∨ z=y (n+1)) ∧
        (∀ v w, S n v → S n w →
          ((S (n+1) v ∧ S (n+1) w ∧ Q v w) ↔
           (S n v ∧ S n w ∧ Q v w))) ∧
        ¬ S n (x (n+1)) ∧ S n (y n) ∧ Q (x (n+1)) (y n) := by
  obtain ⟨X,Q,e,o,f,M,D,p,i,u,bad,no,grow⟩ := rw_failure
  refine ⟨X,Q,e,o,f,M,D,p,i,u,bad,?_,grow⟩
  intro Y R F d
  have h := (no Y R F d).1
  exact ⟨h,fun a U V s => h (au_iff.mpr ⟨a,U,V,s⟩)⟩

#print axioms au_exists
#print axioms au_recorded
#print axioms au_alias
#print axioms au_failure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
