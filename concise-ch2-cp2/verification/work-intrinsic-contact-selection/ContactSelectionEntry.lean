import ContactOperators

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
open NativeIncidencePlane (Power)

open ScriptSign Positive

/-- A version using direct comparisons with the old bound. -/
theorem contact_capped :
    (ReturnsAt K e f o ∧ script_sign_history K) ↔
      contact_candidate (Links K) K e f o ∧ joint_bound K e f o ∧ positive_ladder K e := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨contact_candidate_of_history r h (fun _ _ => Iff.rfl),joint_bound_of_return r,
      ((positive_joint_iff r).mp ((script_sign_history_iff r).mp h)).2⟩
  rintro ⟨⟨g,x,y,rx,ry,nx,ny,ne,px,py⟩,cap,ladder⟩
  have r := contact_fibre_return g cap ⟨x,y,rx,ry,nx,ny,ne,fun z => (px z).mp,fun z => (py z).mp⟩
  exact ⟨r,contact_history r rx (contact_moved r rx nx ((px _).mpr rfl)) ladder⟩

/-- The finite record applies to a whole theorem including its binders. -/
theorem contact_register (P : Prop) (hp : P) :
    ∀ (X : Type) (K : X → X → X → Prop), WholeComparison K → ∀ n : Nat, fold_record K n P := by
  intro X K w n
  obtain ⟨e,f,o,test,prod⟩ := w.trial
  exact fold_write (w.returns test prod) n P hp

theorem contact_record (n : Nat) :
    (ReturnsAt K e f o ∧ script_sign_history K) ↔
      fold_record K n (contact_repeat (Links K)) ∧
      fold_record K n (contact_least (Links K) K e f o) := by
  apply contact_characterization.trans
  constructor
  · intro h
    have r := (contact_characterization.mpr h).1
    exact ⟨fold_write r n _ h.1,fold_write r n _ h.2⟩
  exact fun h => ⟨fold_read n _ h.1,fold_read n _ h.2⟩

/-- Recover the original tests and both new conditions in the
    selected table, at every finite depth. -/
theorem contact_fold (st : Start Q e f o) (test : contact_repeat Q) :
    let A := Dual Q e true
    ∀ n, fold_record A n (Start Q e f o) ∧ fold_record A n (contact_repeat Q) ∧
      fold_record A n (contact_least Q A e f o) ∧
      fold_record A n (∀ m : Nat, ∀ P : Prop, fold_record A m P ↔ P) := by
  obtain ⟨_,_,r,_,least,_⟩ := contact_construct st test
  exact fun n => ⟨fold_write r n _ st,fold_write r n _ test,fold_write r n _ least,
    (fold_rules r n).1⟩

/-- A concrete obstruction at one actual incidence on the real model. -/
theorem contact_real :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ WholeComparison K ∧ Range.Unique K ∧ History.Continues K e f o ∧
      Start (Links K) e f o ∧
      (∃ D m, Dilation (Links K) D ∧ D e m ∧ Links K m e) ∧
      (¬ ∃ T x w, Dilation (Links K) T ∧ T e x ∧ T x w ∧ Links K w e) ∧
      ¬ contact_repeat (Links K) := by
  obtain ⟨r,_,whole,_,_,_,_,cont,_,uniq,_,_,_,_,_,no,_⟩ :=
    Concise.FieldModel.ScriptCheck.real_history
  have miss := fun h => no ((Cycle.roots r).mpr
    ((ordered_cycle_iff r).mp ((contact_phase r (fun _ _ => Iff.rfl)).mp h)))
  exact ⟨_,_,_,_,_,r,whole,uniq,cont,dual_tests_start.mp r.source.diagonal.tests,
    contact_antipode r.spine (geometry r).2.1,miss,fun h => miss (contact_operators_of_repeat r h)⟩

/-- The two conditions are jointly inhabited. They still leave
    the all-state law open on the constructed countable model. -/
theorem contact_exists :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      Start (Links K) e f o ∧ contact_repeat (Links K) ∧ contact_least (Links K) K e f o ∧
      WholeComparison K ∧ ¬ Repeat.Law K e f o ∧
      ∀ n, fold_record K n (contact_repeat (Links K)) ∧
        fold_record K n (contact_least (Links K) K e f o) := by
  obtain ⟨X,K,e,f,o,_,_,r,h,miss⟩ := joint_exists
  obtain ⟨test,least⟩ := contact_characterization.mp ⟨r,h⟩
  exact ⟨X,K,e,f,o,dual_tests_start.mp r.source.diagonal.tests,test,least,
    datum_full r.datum,miss,fun n => (contact_record n).mp ⟨r,h⟩⟩

#print axioms contact_capped
#print axioms contact_register
#print axioms contact_record
#print axioms contact_fold
#print axioms contact_real
#print axioms contact_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
