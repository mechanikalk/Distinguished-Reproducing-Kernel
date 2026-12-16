import LocalFinite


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

/-- If each input pair has a comparison, no extra incidence,
    freshness, name-separation or growth test is needed. -/
theorem lg_table (all : ∀ x y, ∃ z, K x y z) :
    ((∃ a b : X, a≠b) ∧ OrbitEquation K e f o ∧ lg_repeat K e o ∧
      lg_near K e ∧ lr_first K e f) ↔ ReturnsAt K e f o ∧ script_sign_history K := by
  refine Iff.trans ?_ lg_column_iff
  exact ⟨fun d => ⟨d.1,fun x => all x e,d.2⟩,fun d => ⟨d.1,d.2.2⟩⟩

/-- For a table given as a function, the premise of lg_table is proved
    by evaluation. No laws of the comparison function are assumed. -/
theorem lg_function (k : X → X → X) (e f o : X) :
    let A := fun x y z => k x y=z
    ((∃ a b : X, a≠b) ∧ OrbitEquation A e f o ∧ lg_repeat A e o ∧
      lg_near A e ∧ lr_first A e f) ↔ ReturnsAt A e f o ∧ script_sign_history A :=
  lg_table (fun x y => ⟨k x y,rfl⟩)

/-- Reaching every old name in two steps and recovering the first
    neighborhood can be written and read separately at any depth. -/
theorem lg_record (n : Nat) :
    let R := fold_record K n
    lg_input K e f o ↔
     R (Expands K (SaturatedRead K e f (JointRead K e f o))) ∧
     R (∀ x, ∃ z, K x e z) ∧ R (OrbitEquation K e f o) ∧ R (lg_repeat K e o) ∧
     R (lg_near K e) ∧ R (lr_first K e f) ∧
     R (Start (Links K) e f o) ∧ R (Expands K K) ∧
     R (lg_input K e f o ↔ ReturnsAt K e f o ∧ script_sign_history K) ∧
     R (∀ m : Nat, ∀ P : Prop, fold_record K m P ↔ P) := by
  intro R
  constructor
  · intro d
    have r := (lg_exact.mp d).1
    obtain ⟨start,_,_,_,_,grow⟩ := mf_geometry (lg_frame.mp d)
    have put := fold_write r n
    obtain ⟨_,col,eq,_⟩ := lg_finite.mp d
    obtain ⟨ex,rep,near,loc⟩ := d
    exact ⟨put _ ex,put _ col,put _ eq,put _ rep,put _ near,put _ loc,
      put _ start,put _ grow,put _ lg_exact,(fold_rules r n).1⟩
  rintro ⟨a,_,_,f,g,h,_⟩
  exact ⟨fold_read n _ a,
    fold_read n _ f,fold_read n _ g,fold_read n _ h⟩

theorem lg_exists :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X), lg_input K e f o ∧
      (∀ x y, ∃ z, K x y z) ∧ (∀ x y a b, K x y a → K x y b → a=b) ∧
      (∀ n, fold_record K n (lg_input K e f o)) ∧ ¬ Repeat.Law K e f o := by
  obtain ⟨X,K,e,f,o,d,no⟩ := mf_exists
  have r := (mf_exact.mp d).1
  have u := lg_frame.mpr d
  exact ⟨X,K,e,f,o,u,Escape.table_value r,datum_functional r.datum,
    fun n => fold_write r n _ u,no⟩

/-- Expansion and all local orientation and reflection tests can
    hold in a total asymmetric table that lacks the repeat condition. -/
theorem lg_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      (∀ x y, ∃ z, K x y z) ∧ ReturnsAt K e f o ∧
      Expands K (SaturatedRead K e f (JointRead K e f o)) ∧
      lg_near K e ∧ lr_first K e f ∧
      (∃ a b u v, K a b u ∧ K b a v ∧ u≠v) ∧ ¬ ordered_cycle K ∧ ¬ lg_repeat K e o := by
  obtain ⟨X,K,e,f,o,a,b,g,r,_,_,asym,noc,no⟩ := mf_gap
  exact ⟨X,K,e,f,o,Escape.table_value r,r,Release.expands (datum_full r.datum) g,
    fun x _ => a x,fun x z _ => b x z,asym,noc,fun rep => no (mf_back r ((lg_history r).mp rep))⟩

#print axioms lg_table
#print axioms lg_function
#print axioms lg_record
#print axioms lg_exists
#print axioms lg_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
