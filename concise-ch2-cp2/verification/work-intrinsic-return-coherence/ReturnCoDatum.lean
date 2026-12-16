import ReturnCoRecover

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

def co_test (Q : X → X → Prop) (e o : X) (D M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ sc_pair Q D D ∧ co_process (ProbeHit Q D) e o M

def co_datum (Q : X → X → Prop) := ∃ e o D M, co_test Q e o D M

variable {L : X → X → X → Prop}

theorem co_marked : co_test Q e o D M ↔ er_test Q e o D M :=
  and_congr Iff.rfl (and_congr Iff.rfl co_equivalent)

theorem co_exact : co_datum Q ↔ er_datum Q :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => co_marked

theorem co_projective : co_datum Q ↔ pj_datum Q := co_exact.trans er_projective

theorem co_solution : co_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K) :=
  co_exact.trans er_solution

theorem co_equation :
    rf_solution Q e K L ↔ (∃ o D M, co_test Q e o D M) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) :=
  er_equation.trans (and_congr (exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => co_marked.symm) Iff.rfl)

theorem co_respond (h : co_test Q e o D M) :
    rf_solution Q e (Dual Q e true) (Dual Q e false) :=
  er_respond (co_marked.mp h)

theorem co_invert (h : rf_solution Q e K L) : ∃ o D M, co_test Q e o D M :=
  (co_equation.mp h).1

theorem co_unique (p : co_test Q e o D M) (q : co_test Q a b H J) :
    o=b ∧ (∃ T, Bridge Q Q T ∧ T e a) ∧
    ∀ x y z, D x y → H x z → SameRow Q y z :=
  er_unique (co_marked.mp p) (co_marked.mp q)

#print axioms co_test
#print axioms co_datum
#print axioms co_marked
#print axioms co_exact
#print axioms co_projective
#print axioms co_solution
#print axioms co_equation
#print axioms co_respond
#print axioms co_invert
#print axioms co_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
