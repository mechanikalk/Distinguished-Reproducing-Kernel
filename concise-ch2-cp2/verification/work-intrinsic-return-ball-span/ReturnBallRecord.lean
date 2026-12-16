import ReturnBallPair
import ReturnBallReversal
import ReturnBallGrid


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

theorem bs_frame_range (u : cx_frame K e R E F O) :
    ∃ y z, NormBelow R E F O y ∧ Plus R E F y y E ∧ Cube R E y z ∧
      (∀ d, bs_open R (Dual R E false) d ↔ ∃ t, bs_half R E F t ∧ Cube R E t d) ∧
      (∀ d, NormBelow R E F O d →
        (bs_open R (Dual R E false) d ↔ NormLess R E z d ∧ ∃ t, Cube R E t d)) ∧
      (∀ d w, NormBelow R E F O w → Plus R E F d w O →
        (bs_open R (Dual R E false) d ↔ NormLess R E E w ∧ ∃ t, Cube R E t w)) := by
  have h := u.1
  have s := u.2.1
  have obs : rf_observe R E (Dual R E true) (Dual R E false) :=
    (rf_seen (rf_forward h).1).mpr ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  obtain ⟨y,z,oy,half,edge⟩ := bs_eighth s
  exact ⟨y,z,oy,half,edge,fun d => (bs_range h s obs d).2,
    fun _ od => bs_positive h s obs od oy half edge,fun _ _ => bs_negative h s obs⟩

/-- Both tables can record the recovery on their own labels, the
    reversal witness, the exact range in every frame, and their
    finite recording rule. -/
theorem bs_record (h : rf_solution Q e K L) (n m : Nat) :
    fold_record K n (fold_record L m (
      (∀ x, (bs_open (Links K) L x ↔ bs_axis (Links K) e L x) ∧
        (Radial (Links K) e x ↔ bs_six (Links K) e (bs_axis (Links K) e L) x)) ∧
      (∀ x, bs_open (Links K) L x → ¬ Origin (Links K) x) ∧
      (∃ x y d, Radial (Links K) e x ∧ Radial (Links K) e y ∧
        UnitInterior (Links K) x ∧ UnitInterior (Links K) y ∧ L x y d ∧ ¬ L y x d) ∧
      (∀ (Y : Type) (R : Y → Y → Prop) (E F O : Y), cx_frame K e R E F O →
        ∃ y z, NormBelow R E F O y ∧ Plus R E F y y E ∧ Cube R E y z ∧
          (∀ d, bs_open R (Dual R E false) d ↔ ∃ t, bs_half R E F t ∧ Cube R E t d) ∧
          (∀ d, NormBelow R E F O d →
            (bs_open R (Dual R E false) d ↔ NormLess R E z d ∧ ∃ t, Cube R E t d)) ∧
          (∀ d w, NormBelow R E F O w → Plus R E F d w O →
            (bs_open R (Dual R E false) d ↔ NormLess R E E w ∧ ∃ t, Cube R E t w))) ∧
      (∀ j P, (fold_record K j P ↔ P) ∧ (fold_record L j P ↔ P)))) := by
  have fold := po_fold (ev_solution_iff.mp (rf_solution_iff.mp h))
  apply (fold n _).1.mpr
  apply (fold m _).2.mpr
  exact ⟨bs_total h,fun _ => bs_solution_no_pole h,bs_reversal h,
    fun _ _ _ _ _ u => bs_frame_range u,fold⟩

#print axioms bs_frame_range
#print axioms bs_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
