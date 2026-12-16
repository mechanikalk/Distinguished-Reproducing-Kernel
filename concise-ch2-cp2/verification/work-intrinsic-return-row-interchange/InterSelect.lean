import InterLiteral
import InterSwap
import InterTurn
import InterNormalize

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

open Concise.ContactInput

/-- The two recovery steps precede any introduction of coordinates. -/
theorem ixc_frame (h : transverse Q) :
    ∃ e o f M D P, dc_marked Q e o f M D P := by
  obtain ⟨_,_,_,_,_,w⟩ := ixc_literal.mp h
  obtain ⟨_,_,s⟩ := il_turn w
  obtain ⟨_,_,_,_,r⟩ := dc_normalize s
  exact ⟨_,_,_,_,_,_,r⟩

/-- Recover the old witnesses along with an involution commuting
    with every paired motion. The same turn works in every square. -/
theorem ixc_select (h : transverse Q) :
    ∃ e o f M D P, rw_marked Q e o f M D P ∧ D e f ∧
      (∀ x y, D x y → D y x) ∧
      (∀ x y z, D x y → D y z → SameRow Q x z) ∧
      (∀ A B, sc_pair Q A B → ∀ x y z t, D x y → A x z → A y t → D z t) ∧
      (∀ x y z t, D x y → D z t →
        ∃ a, ap_value Q e o x z a ∧ ap_value Q e o y t a) := by
  obtain ⟨_,_,_,_,_,_,w⟩ := ixc_frame h
  exact ⟨_,_,_,_,_,_,ixc_restore w,ixc_axis w am_one_left,
    fun _ _ => ixc_rev,fun _ _ _ => ixc_twice w,fun _ _ p _ _ _ _ => ixc_commute w p,
    fun _ _ _ _ => ixc_compare w⟩

theorem ixc_rows (h : transverse Q) : rows Q := by
  obtain ⟨_,_,_,_,_,_,w⟩ := ixc_frame h
  exact rw_literal.mpr ⟨_,_,_,_,_,_,ixc_restore w⟩

theorem ixc_iff : transverse Q ↔ rows Q :=
  ⟨ixc_rows, fun h => ixc_weaken (un_weaken h)⟩

theorem ixc_previous : transverse Q ↔ unscaled Q :=
  ⟨fun h => un_weaken (ixc_rows h),ixc_weaken⟩

#print axioms ixc_frame
#print axioms ixc_select
#print axioms ixc_rows
#print axioms ixc_iff
#print axioms ixc_previous
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
