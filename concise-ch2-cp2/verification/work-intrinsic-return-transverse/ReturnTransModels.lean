import ReturnTransOpposite
import ReturnKeepModels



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


/-- Even with the simultaneous returning walks, an enumerable model
    realizes the law and moves every row. -/
theorem tr_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M : X → X → Prop),
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧ tr_joint Q e o M ∧ tr_chart Q e o M ∧
      (∀ x y, M x y → ¬ SameRow Q x y) ∧
      ∃ a N, tr_joint Q a o N ∧ tr_chart Q a o N ∧
        (∀ x y z, M x y → N x z → ¬ SameRow Q y z) ∧
        (∀ x y z, M x y → N y z → SameRow Q x z) ∧
        ¬ Agree (Dual Q e true) (Dual Q a true) ∧
        ¬ Agree (Dual Q e false) (Dual Q a false) := by
  obtain ⟨X,K,_,_,_,_,_,num,r,_,_,_,_,_,_,full⟩ := kp_model
  obtain ⟨e,o,g,c⟩ := full
  obtain ⟨M,h⟩ := tr_joint_of g c
  have ch := tr_joint_chart r.thin h
  obtain ⟨a,N,_,j,apart,inv,pos,neg,_⟩ := tr_opposite r.thin h
  exact ⟨X,Links K,e,o,M,num,h,ch,fun _ _ => tr_no_fixed ch,
    a,N,j,tr_joint_chart r.thin j,apart,inv,pos,neg⟩

/-- Even distinct reciprocal partners with the same calibrated unit
    and the crossed test need not admit the returning walks at any marks. -/
theorem tr_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X) (M : X → X → Prop),
      tr_plane (Links K) e o M ∧
      (∀ D T, sc_pair (Links K) D T → ge_cross (Links K) e D T) ∧
      Partners K (sh_table K) e f o ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      Agree (sh_table (sh_table K)) K ∧ ¬ Agree K (sh_table K) ∧
      ¬ ∃ a b N, tr_joint (Links K) a b N := by
  obtain ⟨X,K,_,_,e,f,o,_,_,_,_,_,du,un,twice,sep,_,bad⟩ := kp_gap
  obtain ⟨M,h⟩ := tr_chart_of (dual_tests_start.mp (links_tests du.1))
  obtain ⟨plane,test⟩ := tr_order_iff.mp h
  exact ⟨X,K,e,f,o,M,plane,test,du,un,twice,sep,fun g => bad (tr_binary.mp g)⟩

#print axioms tr_model
#print axioms tr_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
