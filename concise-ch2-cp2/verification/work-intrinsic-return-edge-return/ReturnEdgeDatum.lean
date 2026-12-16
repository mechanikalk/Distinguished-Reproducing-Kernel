import ReturnEdgeGrowth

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
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- A query and its transport may each use a single positive
    contact. Eventual gain is tested only from the reference line. -/
def er_process (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D o o ∧ D x y ∧ Aligned Q e y) ∧
    er_answers Q e o ∧ er_fresh Q e M

def er_test (Q : X → X → Prop) (e o : X) (D M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ sc_pair Q D D ∧ er_process (ProbeHit Q D) e o M

def er_datum (Q : X → X → Prop) := ∃ e o D M, er_test Q e o D M

theorem er_progress : er_process Q e o M ↔ er_flow Q e o M := by
  constructor
  · rintro ⟨sy,m,t,p,r⟩
    exact ⟨sy,m,t,p,er_never sy m.1 r⟩
  intro g
  exact ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,er_fresh_of (er_forward g)⟩

theorem er_same_motion : er_process Q e o M ↔ gr_return Q e o M :=
  er_progress.trans er_return

theorem er_geometry : (∃ M, er_process Q e o M) ↔ lm_law Q e o :=
  (exists_congr fun _ => er_same_motion).trans lm_growth.symm

theorem er_marked : (∃ M, er_test Q e o D M) ↔ lm_test Q e o D := by
  constructor
  · rintro ⟨M,sy,d,p⟩
    exact lm_read.mpr ⟨sy,d,er_geometry.mp ⟨M,p⟩⟩
  intro h
  obtain ⟨sy,d,g⟩ := lm_read.mp h
  obtain ⟨M,p⟩ := er_geometry.mpr g
  exact ⟨M,sy,d,p⟩

theorem er_exact : er_datum Q ↔ lm_datum Q :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => er_marked

theorem er_projective : er_datum Q ↔ pj_datum Q := er_exact.trans lm_exact

theorem er_solution : er_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K) :=
  er_exact.trans lm_from_datum

theorem er_equation :
    rf_solution Q e K L ↔ (∃ o D M, er_test Q e o D M) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) :=
  lm_selection.trans (and_congr (exists_congr fun _ => exists_congr fun _ => er_marked.symm) Iff.rfl)

theorem er_respond (p : er_test Q e o D M) : rf_solution Q e (Dual Q e true) (Dual Q e false) :=
  lm_respond (er_marked.mp ⟨M,p⟩)

theorem er_invert (p : rf_solution Q e K L) : ∃ o D M, er_test Q e o D M :=
  (er_equation.mp p).1

#print axioms er_process
#print axioms er_test
#print axioms er_datum
#print axioms er_progress
#print axioms er_same_motion
#print axioms er_geometry
#print axioms er_marked
#print axioms er_exact
#print axioms er_projective
#print axioms er_solution
#print axioms er_equation
#print axioms er_respond
#print axioms er_invert
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
