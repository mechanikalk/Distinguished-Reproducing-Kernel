import ReturnOrderReplay
import ReturnOrderReturn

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
/-- The marked output of the third power is the product of three
    copies of the recovered double, expressed without numerals. -/
theorem rret_calibrate (w : rw_marked Q e o f M D P)
    (ee : IntrinsicSum Q e e b) (be : IntrinsicSum Q b e c)
    (bb : am_mul Q e o b b d) (bd : am_mul Q e o b d u) :
    (rgc_eval Q e o a e e u ↔ SameRow Q a c) ∧
    (rgc_eval Q e o a e e u ↔
      (∀ x y z, rgc_eval Q e o a x y z ↔ ac_compact Q e o x y z) ∧
      (∀ x y z, rgc_partner Q e o a x y z ↔ ac_partner Q e o x y z)) := by
  have cub : ac_compact Q e o e e u := ⟨e,ap_scalar w am_unit,b,d,ee,bb,bd⟩
  have p := (rgc_third w ee be).1.mpr cub
  have force (h : rgc_eval Q e o a e e u) := (rgc_faithful w h p).mp am_refl
  have next (r : SameRow Q a c) := (ag_rows w am_refl am_refl r).mpr be
  exact ⟨⟨force,fun r => (rgc_third w ee (next r)).1.mpr cub⟩,
    fun h => ⟨fun _ _ _ => (rgc_third w ee (next (force h))).1,
      fun _ _ _ => (rgc_third w ee (next (force h))).2⟩,
    fun h => (h.1 _ _ _).mpr cub⟩

theorem rret_from_rows (h : Concise.ContactInput.rows Q) :
    ∃ e o f M D P b c d u, rw_marked Q e o f M D P ∧
      IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧
      am_mul Q e o b b d ∧ am_mul Q e o b d u ∧
      (∀ a, rgc_eval Q e o a e e u ↔ SameRow Q a c) ∧
      (∀ a, rc_count Q e o a → ¬ SameRow Q a o →
        ∃ N, ((Q e e ∧ N = Links (rgc_partner Q e o a)) ∨
            (¬ Q e e ∧ N = Links (rgc_eval Q e o a))) ∧
          Equivalent Q N ∧ rw_marked N e o f M D P ∧ rc_count N e o a ∧ ¬ SameRow N a o ∧
          ∀ x y z, (rgc_eval Q e o a x y z ↔ rgc_eval N e o a x y z) ∧
            (rgc_partner Q e o a x y z ↔ rgc_partner N e o a x y z)) ∧
      (∀ a, rgc_eval Q e o a e e u ↔
        (∀ x y z, rgc_eval Q e o a x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, rgc_partner Q e o a x y z ↔ ac_partner Q e o x y z)) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  obtain ⟨b,rb,ee,_⟩ := ah_sum w am_unit am_unit
  obtain ⟨c,be⟩ := (an_group w).reversible.total b e
  obtain ⟨d,bb,_⟩ := am_total w rb b
  obtain ⟨u,bd,_⟩ := am_total w rb d
  exact ⟨e,o,f,M,D,P,b,c,d,u,w,ee,be,bb,bd,fun _ => (rret_calibrate w ee be bb bd).1,
    fun _ => rret_replay w,fun _ => (rret_calibrate w ee be bb bd).2⟩

#print axioms rret_calibrate
#print axioms rret_from_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
