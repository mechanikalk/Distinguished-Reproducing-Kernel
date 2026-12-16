import ReturnMacPair
import ReturnMacJoin
import ReturnMacMatch
import ReturnMacRootCriterion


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- The two tables can record the range, the distinction between
    a state and its representation, the inverse law, and the rules
    for nested recording. The thermal condition stays explicit. -/
theorem mc_record (h : rf_solution Q e K L) (r : ReturnsAt K e f o)
    (law : rf_law (Links K) e o) (s : Start (Links K) e f o) (n m : Nat) :
    fold_record K n (fold_record L m (
      (∀ d, (∃ x y, K x y d) ↔ ∃ x y, L x y d) ∧
      (∀ d, NormBelow (Links K) e f e d →
        ((∃ x y, K x y d) ↔ ∃ y, UnitInterior (Links K) y ∧ L y y d)) ∧
      (∀ U, mc_pos (Links K) e f o U →
        ∃ W, mc_pos (Links K) e f o W ∧ mc_cubes (Links K) e f o W U) ∧
      ((∀ U, mc_pos (Links K) e f o U → mc_real (Links K) e f U) ↔
        rv_return K ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P)) ∧
      (rg_decays K e f 3 2 → ∀ U, mc_state (Links K) e f U → ∀ x,
        mc_sum (Links K) e f U (mc_neg (Links K) e f o U) x ↔ mc_point (Links K) e f o x) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  have q := (rf_again h).1
  obtain ⟨_,_,k,l⟩ := (rf_selection (rf_exist.mpr ⟨_,_,_,q⟩)).mp q
  have obs : rf_observe (Links K) e K L := (rf_seen (rf_forward law).1).mpr ⟨k,l⟩
  apply (fold n _).1.mpr
  apply (fold m _).2.mpr
  refine ⟨?_,fun _ ed => mc_ball law s r obs ed,?_,mc_all_points law s r,?_,fold⟩
  · intro d
    have both := mc_output law s obs d
    exact both.1.trans both.2.symm
  · intro U u
    obtain ⟨W,w,c,_⟩ := mc_root law s u
    exact ⟨W,w,c⟩
  intro heat U u x
  exact mc_sum_inv law s ((hr_thermal_iff law s r).mp heat) u

#print axioms mc_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
