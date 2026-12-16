import RowAreaReturn
import ReturnArithmeticModels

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

variable {p q r s n g : X}

/-- The construction is inhabited even on an input for which no old
    frame or framed solution exists, regardless of the chosen marks. -/
theorem rax_model :
    ∃ (X : Type) (Q : X → X → Prop) (e : X) (K L : X → X → X → Prop),
      Concise.ContactInput.rows Q ∧ rax_solution Q e K L ∧ rax_observe Q e K L ∧
      (∀ x y, (∃ z, K x y z ∧ ∀ t, K x y t → SameRow Q t z) ∧
        (∃ z, L x y z ∧ ∀ t, L x y t → SameRow Q t z)) ∧
      (∀ b z N, ¬ sgl_frame Q b z N) ∧ ∀ b U V, ¬ rf_solution Q b U V := by
  obtain ⟨X,Q,e,K,L,s,_,bad,no⟩ := au_alias
  have t := rax_solution_iff.mpr s
  exact ⟨X,Q,e,K,L,rax_input.mpr ⟨e,K,L,t⟩,t,(rax_recover.mp t).2,rax_cells t,bad,no⟩

#print axioms rax_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
