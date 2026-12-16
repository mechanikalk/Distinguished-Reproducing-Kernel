import ReturnLanguageForms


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

def ptl_cube (Q : X → X → Prop) (e a z : X) :=
  ∃ b, ptl_times Q e a a b ∧ ptl_times Q e b a z

def ptl_compact (Q : X → X → Prop) (e x y z : X) :=
  ∃ a, ptl_positive Q e x y a ∧ ptl_cube Q e a z

def ptl_hyperbolic (Q : X → X → Prop) (e x y z : X) :=
  ∃ a, ptl_negative Q e x y a ∧ ∃ d, ptl_cube Q e a d ∧
    ((Origin Q d ∧ Origin Q z) ∨ ptl_inverse Q e d z)

theorem ptl_cubic (h : fc_basis Q e o) (a z : X) : ptl_cube Q e a z ↔ Cube Q e a z :=
  exists_congr fun b => and_congr (ptl_mul h a a b) (ptl_mul h b a z)

theorem ptl_cp (h : fc_basis Q e o) : Agree (ptl_compact Q e) (Dual Q e true) :=
  fun x y z => exists_congr fun a => and_congr (ptl_pos h x y a) (ptl_cubic h a z)

theorem ptl_ch (h : fc_basis Q e o) : Agree (ptl_hyperbolic Q e) (Dual Q e false) :=
  fun x y z => exists_congr fun a => and_congr (ptl_neg h x y a)
    (exists_congr fun d => and_congr (ptl_cubic h a d) (or_congr Iff.rfl (ptl_inv h d z)))

/-- The external index selects a finite formula. Each successor
    appends a point witness and one multiplication. -/
def ptl_power (Q : X → X → Prop) (e x : X) (n : Nat) (z : X) : Prop :=
  Nat.rec (motive:=fun _ => X → Prop) (fun y => Radial Q e x ∧ y=e)
    (fun _ prev b => ∃ a, prev a ∧ ptl_times Q e a x b) n z

theorem ptl_pow (h : fc_basis Q e o) (x : X) (n : Nat) (z : X) :
    ptl_power Q e x n z ↔ Projective.power Q e x n z := by
  induction n generalizing z with
  | zero => exact Iff.rfl
  | succ n ih => exact exists_congr fun a => and_congr (ih a) (ptl_mul h a x z)

#print axioms ptl_cube
#print axioms ptl_compact
#print axioms ptl_hyperbolic
#print axioms ptl_cubic
#print axioms ptl_cp
#print axioms ptl_ch
#print axioms ptl_power
#print axioms ptl_pow
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
