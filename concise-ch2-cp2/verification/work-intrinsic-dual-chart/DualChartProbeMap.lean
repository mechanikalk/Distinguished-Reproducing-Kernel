import DualChartProbeMain
import DualChartInterior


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


variable {s q n : X}

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {A B C U V E Z : Y}

theorem dc_probe_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (sym : ∀ x y, Q x y → Q y x)
    (dx : G x U) (dy : G y V) (da : G a A) (db : G b B) (dc : G c C) :
    dc_probe Q e x y a b c ↔ dc_probe R E U V A B C := by
  refine ir_carry_exists d fun dk => ir_carry_exists d fun dl =>
    ir_carry_exists d fun du => ir_carry_exists d fun dv => ?_
  refine and_congr (ir_carry_plus p s d de de de dk) ?_
  refine and_congr (ir_carry_plus p s d de dk de dl) ?_
  refine and_congr (ir_carry_scale p s d de dk du dx) ?_
  refine and_congr (ir_carry_scale p s d de dl dv dx) ?_
  refine and_congr (dc_interior_map d sym du) ?_
  refine and_congr (dc_interior_map d sym dv) ?_
  refine and_congr (ir_carry_dual p s d de false dx dy da) ?_
  exact and_congr (ir_carry_dual p s d de false du dy db)
    (ir_carry_dual p s d de false dv dy dc)

theorem dc_part_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (dk : G k U) (da : G a A) (dz : G z Z) :
    dc_part Q e k a z ↔ dc_part R E U A Z := by
  refine ir_carry_exists d fun db => ir_carry_exists d fun dc =>
    ir_carry_exists d fun dt => ?_
  refine and_congr (ir_carry_times p s d de dk db dz) ?_
  refine and_congr (ir_carry_plus p s d de db dc de) ?_
  exact and_congr (ir_carry_cube p s d de dc dt)
    (or_congr (and_congr (d.origin dt) (d.origin da)) (ir_carry_inverse p s d de dt da))

theorem dc_reading_map (p : DistinctAxis Q e) (s : DistinctAxis R E) (d : Bridge Q R G)
    (de : G e E) (da : G a A) (db : G b B) (dc : G c C) (dz : G z Z) :
    dc_reading Q e a b c z ↔ dc_reading R E A B C Z := by
  refine ir_carry_exists d fun dk => ir_carry_exists d fun dl => ?_
  refine and_congr (ir_carry_plus p s d de de de dk) ?_
  refine and_congr (ir_carry_plus p s d de dk de dl) ?_
  refine and_congr (dc_part_map p s d de de da dz) ?_
  exact and_congr (dc_part_map p s d de dk db dz) (dc_part_map p s d de dl dc dz)

#print axioms dc_probe_map
#print axioms dc_part_map
#print axioms dc_reading_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
