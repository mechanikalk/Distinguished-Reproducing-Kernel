import ReturnMacTwin
import ReturnMacRootImage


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

/-- Matching upper values have matching nonnegative cube roots. This
    direction needs no bound by marks. -/
theorem mc_root_twin (h : rf_law Q e o) (s : Start Q e f o) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T) {A : X → Prop} {B : Y → Prop}
    (u : mc_pos Q e f o U) (v : mc_pos R E F O V)
    (left : mc_cubes Q e f o U A) (right : mc_cubes R E F O V B)
    (same : mc_twin T A B) : mc_twin T U V := by
  intro x y i
  have ax := cb_real s (m.1 i).1
  have zero := (ge_match_unit s t m).2
  rcases lub_total h s (adjoint_zero s.1.spine) ax with ox|xo
  · obtain ⟨a,b,xx,xa⟩ := mc_root_data s ox
    have ca := cb_mul (m.1 i).1 (m.1 i).1 xx
    obtain ⟨j,ij⟩ := m.2.1 a ca
    obtain ⟨l,il⟩ := m.2.1 b (cb_mul ca (m.1 i).1 xa)
    have mul : ir_carry T (Times Q e f) (Times R E F) := m.2.2.2.2
    have oy := ge_match_order h s t m zero i ox
    exact (left x a b ox xx xa).trans ((same b l il).trans
      (right y j l oy ((mul i i ij).mp xx) ((mul ij i il).mp xa)).symm)
  exact ⟨fun _ => mc_down t v.1 v.2 (ge_match_order h s t m i zero xo),
    fun _ => mc_down s u.1 u.2 xo⟩

theorem mc_same_right (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) {B : Y → Prop}
    (v : mc_state R E F V) (b : mc_state R E F B)
    (w : mc_twin T U V) (z : mc_twin T U B) : ∀ y, V y → B y := by
  apply mc_compare k t bd' v b
  intro y cy vy
  obtain ⟨x,xy⟩ := m.2.2.1 y cy
  exact (z x y xy).mp ((w x y xy).mpr vy)

theorem mc_cubic_twin (h : rf_law Q e o) (s : Start Q e f o) (bd : hr_bounded Q e f)
    (k : rf_law R E O) (t : Start R E F O) (bd' : hr_bounded R E F)
    (m : ge_match Q e f o R E F O T) {A : X → Prop} {B : Y → Prop}
    (u : mc_pos Q e f o U) (v : mc_pos R E F O V)
    (a : mc_pos Q e f o A) (b : mc_pos R E F O B)
    (left : mc_cubes Q e f o U A) (right : mc_cubes R E F O V B) :
    mc_twin T U V ↔ mc_twin T A B := by
  refine ⟨?_,mc_root_twin h s t m u v left right⟩
  intro w
  obtain ⟨D,d,ad,_⟩ := mc_send h s bd k t bd' m a.1
  have dp : mc_pos R E F O D := ⟨d,(ad _ _ (ge_match_unit s t m).2).mp a.2⟩
  obtain ⟨W,p,wd,_⟩ := mc_root k t dp
  have uw := mc_root_twin h s t m u p left wd ad
  have vb := (mc_root_iso k t bd' v b p dp right wd).mp (mc_same_right k t bd' m v.1 p.1 w uw)
  have dv := (mc_root_iso k t bd' p dp v b wd right).mp (mc_same_right k t bd' m p.1 v.1 uw w)
  exact fun x y j => (ad x y j).trans ⟨dv y,vb y⟩

#print axioms mc_root_twin
#print axioms mc_same_right
#print axioms mc_cubic_twin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
