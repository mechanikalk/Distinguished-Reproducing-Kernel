import ReturnMeetGrowth

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

/-- A test on one shift and the incidence trials. The displacement is
tested for fixed points only on the reference direction. -/
def mt_process (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
  (∀ x, Radial Q e x → ¬ M x x) ∧ co_turns Q e o ∧
  ∀ D, sc_pair Q D D → co_trials Q e o D

def mt_datum (Q : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧
    ∃ e o D M, sc_pair Q D D ∧ mt_process (ProbeHit Q D) e o M

/-- Both directions keep the original displacement and both marks. -/
theorem mt_equivalent : mt_process Q e o M ↔ co_process Q e o M := by
  constructor
  · rintro ⟨sy,m,free,turns,all⟩
    have zero := mt_origin sy m (free e (.inl rfl)) turns
    exact ⟨sy,m,mt_growth sy m free turns,fun _ => ⟨o,zero_axis zero,zero_axis zero⟩,turns,all⟩
  rintro ⟨sy,m,fresh,_,turns,all⟩
  exact ⟨sy,m,er_never sy m.1 fresh,turns,all⟩

theorem mt_marked : co_test Q e o D M ↔ (∀ x y, Q x y → Q y x) ∧
    sc_pair Q D D ∧ mt_process (ProbeHit Q D) e o M :=
  and_congr Iff.rfl (and_congr Iff.rfl mt_equivalent.symm)

theorem mt_exact : mt_datum Q ↔ co_datum Q := by
  constructor
  · rintro ⟨sy,e,o,D,M,d,h⟩
    exact ⟨e,o,D,M,mt_marked.mpr ⟨sy,d,h⟩⟩
  rintro ⟨e,o,D,M,h⟩
  exact ⟨h.1,e,o,D,M,(mt_marked.mp h).2⟩

theorem mt_solution : mt_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K) :=
  mt_exact.trans co_solution

theorem mt_equation {L : X → X → X → Prop} :
    rf_solution Q e K L ↔
      (∃ o D M, (∀ x y, Q x y → Q y x) ∧ sc_pair Q D D ∧
        mt_process (ProbeHit Q D) e o M) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) :=
  co_equation.trans (and_congr (exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => mt_marked) Iff.rfl)

/-- No two different times have identical rows, from any starting
label. The next new positive is absent from the entire preceding history. -/
theorem mt_history (h : mt_process Q e o M) (x : X) :
    (∀ n m y z, gr_path M x n y → gr_path M x m z → (SameRow Q y z ↔ n=m)) ∧
    ∀ n, ∃ i y t, (i=n+1 ∨ i=n+2) ∧ gr_path M x i y ∧ Radial Q e t ∧ Q y t ∧
      (∀ z, gr_past Q M x n z → ¬ Q z t) ∧
      ∀ j z, gr_path M x j z → (Q z t ↔ j=i) := by
  have r := co_motion.mp (mt_equivalent.mp h)
  exact ⟨fun _ _ _ _ p q => (gr_clock r p q).2,er_past r x⟩

theorem mt_unstopped (h : mt_process Q e o M) (x y : X) (xy : M x y) : ¬ SameRow Q x y := by
  intro row
  have a : gr_path M x 0 x := fun _ p _ => p
  have b : gr_path M x 1 y := fun _ p step => step 0 x y p xy
  have no := ((mt_history h x).1 _ _ _ _ a b).mp row
  exact Nat.noConfusion no

#print axioms mt_process
#print axioms mt_datum
#print axioms mt_equivalent
#print axioms mt_marked
#print axioms mt_exact
#print axioms mt_solution
#print axioms mt_equation
#print axioms mt_history
#print axioms mt_unstopped
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
