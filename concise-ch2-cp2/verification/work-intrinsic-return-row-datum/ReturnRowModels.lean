import ReturnOneModels
import ReturnPointFailure
import ReturnRowRegister
import ReturnRowJoint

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
theorem rw_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      rf_solution Q e K L ∧ rw_solution Q e K L ∧
      pure_record K (pure_record L (Concise.ContactInput.rows Q ∧ rw_indexed Q)) := by
  obtain ⟨X,Q,h,_⟩ := op_exists
  obtain ⟨e,K,L,sol⟩ := op_solution.mp h
  have s := (rw_split.mp sol).2
  exact ⟨X,Q,e,K,L,sol,s,(rw_both s).mpr (rw_answer_iff.mp ⟨_,_,_,s⟩)⟩

theorem rw_recorded {Z : Prop} :
    (∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      rw_solution Q e K L ∧ pure_record K (pure_record L Z)) ↔ Z := by
  constructor
  · rintro ⟨_,_,_,_,_,s,r⟩
    exact (rw_both s).mp r
  intro z
  obtain ⟨X,Q,e,K,L,_,s,_⟩ := rw_exists
  exact ⟨X,Q,e,K,L,s,(rw_both s).mpr z⟩

theorem rw_alias :
    ∃ (Y : Type) (R : Y → Y → Prop) (E O I : Y) (M D : Y → Y → Prop)
      (a : Y) (U V : Y → Y → Y → Prop),
      pt_endpoints R E O I M D ∧ Concise.ContactInput.rows R ∧ rw_indexed R ∧
      rw_solution R a U V ∧ pure_record U (pure_record V (Concise.ContactInput.rows R)) ∧
      (∀ b z N, ¬ sgl_frame R b z N) ∧ ∀ b K L, ¬ rf_solution R b K L := by
  obtain ⟨X,Q,e,K,L,sol,s,_⟩ := rw_exists
  obtain ⟨Y,R,F,E,O,I,M,D,d,p,bad,no⟩ :=
    pt_obstruction (op_equivalent.mp (op_solution.mpr ⟨e,K,L,sol⟩))
  obtain ⟨a,de⟩ := d.left e
  obtain ⟨U,V,r⟩ := (rw_bridge_iff d de).mp ⟨K,L,s⟩
  have ok := rw_answer_iff.mp ⟨a,U,V,r⟩
  exact ⟨Y,R,E,O,I,M,D,a,U,V,p,ok.1,ok.2,r,(rw_both r).mpr ok.1,fun _ _ _ fr =>
    bad (op_equivalent.mp (rw_joint.mpr ⟨ok.1,_,_,_,fr⟩)),no⟩

/-- The growing example fails the purely relational test in every
    presentation. A failure of coding cannot explain this example. -/
theorem rw_failure :
    ∃ (X : Type) (Q : X → X → Prop) (e o f : X) (M D : X → X → Prop),
      ls_partial Q e o f M D ∧ rw_indexed Q ∧ (∃ P, op_phase Q e P) ∧
      ¬ Concise.ContactInput.rows Q ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop), Bridge Q R F →
        ¬ Concise.ContactInput.rows R ∧ ∀ a U V, ¬ rw_solution R a U V) ∧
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
  obtain ⟨X,Q,e,o,f,M,D,p,phase,_,bad,_,grow⟩ := op_failure
  have fr := ls_partial_frame p
  have no : ¬ Concise.ContactInput.rows Q := fun ok => bad (rw_joint.mpr ⟨ok,_,_,_,fr⟩)
  refine ⟨X,Q,e,o,f,M,D,p,rw_index_of_frame fr,phase,no,?_,grow⟩
  intro Y R F d
  have miss : ¬ Concise.ContactInput.rows R := fun h => no ((rw_natural d).mpr h)
  exact ⟨miss,fun _ _ _ r => miss (rw_answer_iff.mp ⟨_,_,_,r⟩).1⟩

#print axioms rw_exists
#print axioms rw_recorded
#print axioms rw_alias
#print axioms rw_failure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
