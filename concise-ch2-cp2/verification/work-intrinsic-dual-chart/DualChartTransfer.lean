import DualChartDecode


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

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop}
variable {E F O A B C J L P U V W : Y}

theorem dc_sixth_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (dx : G x A) (da : G a U) :
    dc_sixth Q e x a ↔ dc_sixth R E A U := by
  refine and_congr (ir_carry_exists d fun dz => ir_carry_exists d fun dc => ?_) ?_
  · exact and_congr (ir_carry_star p s d de dz dc) (ir_carry_times p s d de dz dc da)
  exact ir_carry_exists d fun dw =>
    and_congr (ir_carry_times p s d de da da dw) (ir_carry_cube p s d de dw dx)

theorem dc_decode_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (dx : G x A) (dy : G y B)
    (dj : G j J) (dk : G k U) (dl : G l V) (dz : G z W) :
    dc_decode Q e x y j k l z ↔ dc_decode R E A B J U V W := by
  refine ir_carry_exists d fun da => ir_carry_exists d fun db => ir_carry_exists d fun dh =>
    ir_carry_exists d fun dt => ir_carry_exists d fun dc => ir_carry_exists d fun dw => ?_
  refine and_congr (dc_sixth_map p s d de dx da) ?_
  refine and_congr (dc_sixth_map p s d de dy db) ?_
  refine and_congr (dc_reading_map p s d de dj dk dl dh) ?_
  refine and_congr (ir_carry_times p s d de da db dt) ?_
  refine and_congr (ir_carry_times p s d de dt dh dc) ?_
  exact and_congr (ir_carry_plus p s d de de dc dw) (ir_carry_cube p s d de dw dz)

#print axioms dc_sixth_map
#print axioms dc_decode_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
