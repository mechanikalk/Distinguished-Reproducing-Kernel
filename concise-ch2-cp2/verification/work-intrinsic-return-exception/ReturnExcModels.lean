import ReturnExcRecord
import ReturnTransModels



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


/-- The theory with no calibration clauses is realized with repeated
    names. It rules out any separated full comparison with these links. -/
theorem ex_duplicate_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M : X → X → Prop),
      ex_joint Q e o M ∧ ¬ Thin Q ∧
      (¬ ∃ B, Equivalent Q (Links B) ∧ cl_datum B) ∧
      (∀ x, Origin Q x ↔ x=o) ∧ (∀ x, rb_still Q x ↔ x=o) ∧
      (∀ x y, Radial Q e x → (M x y ↔ Projective.plus Q e e x y)) ∧
      (∀ x y, M x y → ¬ SameRow Q x y) ∧ ir_table (Dual Q e true) := by
  obtain ⟨X,K,_,_,_,_,_,_,r,_,_,_,_,_,_,e,o,g,c⟩ := kp_model
  have cl : cl_datum (Dual (Links K) e true) := ir_table_iff.mpr ⟨by
    intro x y row
    have v := (ir_read g c).1
    exact r.thin (fun z => (v x z).trans ((row z).trans (v y z).symm)),
    ir_reproduce g c⟩
  obtain ⟨Q,a,b,_,u,v,bad,_⟩ := ir_duplicate cl
  obtain ⟨M,h⟩ := ex_marked.mpr ⟨u,v⟩
  obtain ⟨_,p,q,_⟩ := ex_projections h
  exact ⟨_,Q,a,b,M,h,bad,fun w => bad (ir_old.mp (sc_iff.mpr w)).1,
    fun x => (p x).1,q,fun _ _ => ex_successor h,fun _ _ => ex_free h,ir_reproduce u v⟩

/-- Removing the calibration clauses leaves the two orientations
    and the enumerable model intact. -/
theorem ex_two_choices :
    ∃ (X : Type) (Q : X → X → Prop) (e o a : X) (M N : X → X → Prop),
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧ ex_joint Q e o M ∧ ex_joint Q a o N ∧
      (∀ x y z, M x y → N x z → ¬ SameRow Q y z) ∧
      (∀ x y z, M x y → N y z → SameRow Q x z) ∧
      ¬ Agree (Dual Q e true) (Dual Q a true) ∧ ¬ Agree (Dual Q e false) (Dual Q a false) := by
  obtain ⟨X,Q,e,o,M,num,h,_,_,a,N,k,_,rest⟩ := tr_model
  exact ⟨X,Q,e,o,a,M,N,num,ex_exact.mpr h,ex_exact.mpr k,rest⟩

theorem ex_cycle_gap :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M : X → X → Prop),
      ex_plane Q e o M ∧ (∀ D T, sc_pair Q D T → ge_cross Q e D T) ∧
      ¬ ∃ a b N, ex_joint Q a b N := by
  obtain ⟨X,K,e,_,o,M,p,c,_,_,_,_,bad⟩ := tr_gap
  exact ⟨X,Links K,e,o,M,ex_plane_iff.mpr p,c,fun ⟨a,b,N,h⟩ => bad ⟨a,b,N,ex_exact.mp h⟩⟩

#print axioms ex_duplicate_model
#print axioms ex_two_choices
#print axioms ex_cycle_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
