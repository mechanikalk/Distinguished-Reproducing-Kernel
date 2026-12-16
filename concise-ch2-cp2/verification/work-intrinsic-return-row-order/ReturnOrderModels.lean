import ReturnOrderCalibration
import ReturnOrderNumerals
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
/-- A closed instance also has internal counting, a nonempty ball,
    and different numerical returns with the same two decoded contacts. -/
theorem rord_exists :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Concise.ContactInput.rows Q ∧ au_solution Q e K L ∧
      (∀ x y, rc_count Q e o x → IntrinsicSum Q x e y → ¬ SameRow Q y o) ∧
      (∃ x, rball Q e o x ∧ ¬ SameRow Q x o) ∧
      Equivalent (Links (rgc_eval Q e o e)) (Links K) ∧
      Equivalent (Links (rgc_partner Q e o e)) (Links L) ∧
      ∃ b, IntrinsicSum Q e e b ∧ rgc_eval Q e o e e e b ∧
        ∀ z, K e e z → ¬ SameRow Q b z := by
  obtain ⟨X,Q,a,U,V,s,_⟩ := au_exists
  have h := au_iff.mpr ⟨a,U,V,s⟩
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  exact ⟨X,Q,e,o,_,_,h,au_build w,fun _ _ => roc_live w,rball_nonzero w,rgc_linear w⟩

#print axioms rord_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
