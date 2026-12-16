import ReturnGrowRecord
import ReturnGrowDilateModel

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


/-- Opposite units really disagree on both tables with the original
    names. The same example exhibits a single incidence symmetry
    transporting both signs, their operations and all finite histories. -/
theorem gr_opposite :
    ∃ (X : Type) (Q : X → X → Prop) (e o a : X) (M N D : X → X → Prop),
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧ gr_return Q e o M ∧ gr_return Q a o N ∧
      (∀ x y z, M x y → N y z → SameRow Q x z) ∧
      ¬ Agree (Dual Q e true) (Dual Q a true) ∧ ¬ Agree (Dual Q e false) (Dual Q a false) ∧
      Bridge Q Q D ∧ D e a ∧ D o o ∧ ir_carry_ops D Q Q e a ∧
      (∀ sign, ir_carry D (Dual Q e sign) (Dual Q a sign)) ∧
      ∀ x y u v n, D x u → D y v → (gr_past Q M x n y ↔ gr_past Q N u n v) := by
  obtain ⟨X,Q,e,o,a,M,N,num,m,n,_,back,bad,bad'⟩ := ex_two_choices
  have g := gr_exact.mpr m
  have h := gr_exact.mpr n
  obtain ⟨D,d,ea,oo,ops,t,_,past⟩ := gr_select g h (bridge_identity Q)
  exact ⟨X,Q,e,o,a,M,N,D,num,g,h,back,bad,bad',d,ea,oo,ops,fun s => (t s).1,past⟩

/-- The scale obstruction and strict growth coexist on a single
    relation with indistinguishable point names. -/
theorem gr_duplicate :
    ∃ (X : Type) (Q : X → X → Prop) (e o a : X) (M N : X → X → Prop),
      ¬ Thin Q ∧ gr_return Q e o M ∧ gr_base Q a o N ∧
      (∀ x n, ∃ y, gr_past Q M x (n+1) y ∧ ¬ gr_past Q M x n y) ∧
      (∃ x, Radial Q a x ∧ N x x ∧ ∀ n y, gr_path N x n y → SameRow Q x y) ∧
      ¬ ∃ i T, gr_return Q a i T := by
  obtain ⟨X,Q,e,o,M,g,bad,_⟩ := ex_duplicate_model
  have h := gr_exact.mpr g
  obtain ⟨a,N,_,_,_,base,stop,no⟩ := gr_trap h
  refine ⟨X,Q,e,o,a,M,N,bad,h,base,?_,stop,no⟩
  intro x n
  obtain ⟨_,_,y,_,t,s,_⟩ := gr_grows h x n
  exact ⟨y,t,s⟩

#print axioms gr_opposite
#print axioms gr_duplicate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
