import BinaryReturnMoveProbe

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

variable {R : X → X → Prop}

theorem bn_move_slide (s : Equivalent Q R) (m : Slide Q f M) :
    Slide R f M := ⟨parallel_under s m.toParallel,fun t => (s.same _ _ _).mp (m.along t)⟩

theorem bn_move_axis (s : Equivalent Q R) (e x : X) : br_axis Q e x ↔ br_axis R e x :=
  exists_congr fun _ => and_congr (s.radial _ _) ⟨probes_under s,probes_under s.reverse⟩

theorem bn_move_entry (s : Equivalent Q R) (e f o x y a : X) :
    br_entry Q e f o x y a ↔ br_entry R e f o x y a :=
  exists_congr fun _ => exists_congr fun _ => and_congr (s.radial _ _)
    (and_congr ⟨bn_move_seen s,bn_move_seen s.reverse⟩
      (and_congr ⟨bn_move_slide s,bn_move_slide s.reverse⟩ Iff.rfl))

theorem bn_move_shift (s : Equivalent Q R) (e f o x y a : X) :
    ShiftEntry Q e f o x y a ↔ ShiftEntry R e f o x y a :=
  exists_congr fun _ => exists_congr fun _ => and_congr (s.radial _ _)
    (and_congr ⟨probes_under s,probes_under s.reverse⟩
      (and_congr ⟨bn_move_slide s,bn_move_slide s.reverse⟩ Iff.rfl))

theorem bn_move_scale (s : Equivalent Q R) (e o a x y : X) :
    PointScale Q e o a x y ↔ PointScale R e o a x y :=
  or_congr Iff.rfl (exists_congr fun _ =>
    and_congr ⟨parallel_under s,parallel_under s.reverse⟩ Iff.rfl)

theorem bn_move_projection (s : Equivalent Q R) (e f o x y u v : X) :
    br_projection Q e f o x y u v ↔ br_projection R e f o x y u v :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (bn_move_shift s _ _ _ _ _ _) (and_congr (bn_move_shift s _ _ _ _ _ _)
      (and_congr (s.radial _ _) (and_congr (s.radial _ _)
        (and_congr (bn_move_scale s _ _ _ _ _) (bn_move_scale s _ _ _ _ _)))))

theorem bn_move_trip (s : Equivalent Q R) (e f o x y u v : X) :
    br_trip Q e f o x y u v ↔ br_trip R e f o x y u v :=
  exists_congr fun _ =>
    and_congr (bn_move_projection s _ _ _ _ _ _ _) (bn_move_projection s _ _ _ _ _ _ _)

/-- The initial collections of symmetries need only agree at each
    motion. The induction carries a corresponding collection after
    every stabilization, without equating predicates. -/
theorem bn_stop_to (s : Equivalent Q R) (h : br_stop Q e f o t) :
    br_stop R e f o t := by
  obtain ⟨u,F,x,run,fin,row⟩ := h
  have step : ∃ G, (∀ D, F D ↔ G D) ∧
      Inspect R (ProbeSymmetry R) (br_trip R e f o) e o t G x u := by
    apply run (fun H a b => ∃ G, (∀ D, H D ↔ G D) ∧
      Inspect R (ProbeSymmetry R) (br_trip R e f o) e o t G a b)
    · exact ⟨ProbeSymmetry R,fun _ => ⟨bn_move_symmetry s,bn_move_symmetry s.reverse⟩,
        fun _ start _ => start⟩
    rintro H a b y v ⟨G,hg,path⟩ ⟨D,d,dy⟩ ⟨M,z,m,my,turn⟩ trip
    refine ⟨Stabilize G y,fun _ => and_congr (hg _) Iff.rfl,?_⟩
    intro P init next
    exact next G a b y v (path P init next) ⟨D,bn_move_symmetry s d,dy⟩
      ⟨M,z,(hg M).mp m,my,(half_under s y z).mp turn⟩
      ((bn_move_trip s _ _ _ _ _ _ _).mp trip)
  obtain ⟨G,fg,path⟩ := step
  refine ⟨u,G,x,path,?_,(s.row _ _).mp row⟩
  intro D d a b ab
  obtain ⟨q,n⟩ := fin D ((fg D).mpr d) a b ab
  exact ⟨(s.row _ _).mp q,n⟩

theorem bn_move_stop (s : Equivalent Q R) (e f o t : X) :
    br_stop Q e f o t ↔ br_stop R e f o t :=
  ⟨bn_stop_to s,bn_stop_to s.reverse⟩

#print axioms bn_move_slide
#print axioms bn_move_axis
#print axioms bn_move_entry
#print axioms bn_move_shift
#print axioms bn_move_scale
#print axioms bn_move_projection
#print axioms bn_move_trip
#print axioms bn_stop_to
#print axioms bn_move_stop
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

