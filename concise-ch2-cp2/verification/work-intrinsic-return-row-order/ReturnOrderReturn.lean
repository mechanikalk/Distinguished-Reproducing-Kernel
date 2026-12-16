import ReturnOrderMark
import ReturnOrderField
import ReturnOrderBall
import ReturnOrderFaithful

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
/-- Work at one and the same witness throughout. In particular the
    contacts used in the unit test, the powers, and the pole test need
    no identification between different choices of frame. -/
theorem rord_return (h : Concise.ContactInput.rows Q) :
    ∃ e o f M D P K L, rw_marked Q e o f M D P ∧ au_solution Q e K L ∧
      (∀ x, (AtUnit K x ↔ SameRow Q x e) ∧ (AtUnit L x ↔ SameRow Q x e)) ∧
      (∀ x y, ap_value Q e o x x y → ro_real_square Q e o y) ∧
      (∀ x y, rc_count Q e o x → IntrinsicSum Q x e y →
        ro_less Q e o x y ∧ ¬ SameRow Q y o) ∧
      (∀ x a, (∃ y, rpow_at Q e o x a y) ↔ Aligned Q e x ∧ rc_count Q e o a) ∧
      (∀ q t, (∃ x y, aq_read Q e o x y q t) ↔
        ro_real_square Q e o q ∧ ro_real_square Q e o t ∧ IntrinsicSum Q q t e) ∧
      rball_closed Q e o (rball Q e o) ∧
      (∀ x, rball Q e o x ↔ ∀ t u, ro_real_square Q e o t →
        (ro_less Q e o t e ∨ SameRow Q t e) → am_mul Q e o t x u → ¬ L x u o) ∧
      (∀ Z, (∃ x, ReadsBit K Z x ∧ ReadsBit L Z x) ↔ Z ∨ ¬ Z) ∧
      ∀ T, pure_chain K L
        (Concise.ContactInput.rows Q ∧ au_solution Q e K L ∧
          (∀ (a : X) N U V x, au_solution N a U V →
            ((AtUnit U x ↔ SameRow N x a) ∧ (AtUnit V x ↔ SameRow N x a))) ∧
          ∀ Z W, pure_chain K L Z W → (W ↔ Z)) T → T := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  have s := au_build w
  exact ⟨e,o,f,M,D,P,_,_,w,s,fun _ => rmark_unit s,fun _ _ => ro_diag w,
    fun _ _ c t => ⟨roc_next w t,roc_live w c t⟩,fun _ _ => rpow_domain w,
    fun _ _ => rm_range w,rball_contract w,fun _ => rball_radial w,fun _ => rbit_limit s,
    au_register _ ⟨h,s,fun _ _ _ _ _ p => rmark_unit p,fun _ _ => au_chain_iff s⟩ X Q e _ _ s⟩

#print axioms rord_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
