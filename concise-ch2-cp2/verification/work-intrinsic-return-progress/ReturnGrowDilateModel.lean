import ReturnGrowDilateLift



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

/-- The same enumerable model has a genuine unit motion, and a
    distinct dilation passing all tests except the surviving contact. -/
theorem gr_dilate_witness :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M : X → X → Prop),
      (∃ put : Nat → X, ∀ x, ∃ n, put n=x) ∧ Thin Q ∧ ex_joint Q e o M ∧
      ∃ a N, Radial Q e a ∧ a≠e ∧ a≠o ∧ ex_shift Q a o N ∧ ge_axis Q a o ∧
        (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q a y ∧ ge_cross Q a D D) ∧
        (∃ x, Radial Q a x ∧ N x x) ∧ ¬ tr_step Q a o N ∧ ¬ ∃ i T, ex_joint Q a i T := by
  obtain ⟨X,Q,e,o,M,num,r,g,_⟩ := tr_model
  have h := ex_exact.mpr r
  exact ⟨X,Q,e,o,M,num,g.2.1,h,gr_dilate_unrestricted h⟩

theorem gr_dilate_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (M : X → X → Prop),
      (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧ e≠o ∧ ge_axis Q e o ∧
      (∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y ∧ ge_cross Q e D D) ∧
      ∃ x, M x x := by
  obtain ⟨X,Q,_,o,_,_,_,h,e,M,_,_,ne,m,axis,turn,⟨x,_,xx⟩,_⟩ := gr_dilate_witness
  exact ⟨X,Q,e,o,M,h.1,m,ne,axis,turn,x,xx⟩

#print axioms gr_dilate_witness
#print axioms gr_dilate_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
