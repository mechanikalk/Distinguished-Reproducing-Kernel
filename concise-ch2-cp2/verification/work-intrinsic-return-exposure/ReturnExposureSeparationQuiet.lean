import ReturnExposureSeparationAxis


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

/-- Agreement on normal probes only depends on the axial direction. -/
theorem ev_axis_quiet (ax : AxisOrbit K e o) (ho : Origin (Links K) o)
    (r : Aligned (Links K) e x) (nx : ¬ Origin (Links K) x) (k : X) :
    sx_quiet (Links K) x k ↔ sx_quiet (Links K) e k := by
  have p := sc_at ho ax nx r
  have test (a : X) : sx_quiet (Links K) a k ↔ Same (Links K) a k o :=
    ⟨fun z w rw => ⟨fun h => (z _ rw h).elim,fun h => (ho _ h).elim⟩,
     fun s w rw h => ho _ ((s w rw).mp h)⟩
  exact (test x).trans ((cm_partner_same p _ _).trans (test e).symm)

theorem ev_axial (g : sc_base Q e o) (ax : pj_axis Q e o) (r : Aligned Q e x) :
    ev_step Q x e e := by
  have axes := pj_axes g ax
  obtain ⟨sym,_,zero,sh,turn,_⟩ := g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  have nz := (s.origin _).mp zero
  have live := fun t => ne ((s.origin _).mpr t)
  have rev := sc_orient s (sc_position s turn)
  have xr := (aligned_change s _ _).mp r
  intro k q w rw
  have nk : ¬ Origin Q k := fun h => ne (fun t v => q t (.inr (fun ⟨l,z,_⟩ => h l z)) v)
  refine ⟨fun h => ?_,fun h => (q w rw h).elim⟩
  have nx : ¬ Origin Q x := fun z => z w h
  have quiet := sc_reverse nz axes rev live ((sc_transfer s).mp q)
  have next := (ev_axis_quiet axes nz xr (fun z => nx ((s.origin _).mpr z)) k).mpr quiet
  exact ((sc_transfer s).mpr
    (sc_reverse nz axes rev (fun z => nk ((s.origin _).mpr z)) next) w rw h).elim

theorem ev_bridge (sym : ∀ x y, Q x y → Q y x) (d : sc_turn Q D) : Bridge Q Q D :=
  ⟨d.1,d.2.1,fun h k => rb_turn_edge sym d h k⟩

/-- Self-silence is equivalent to the zero row, before choosing any
    complementary direction. -/
theorem ev_anisotropy (g : sc_base Q e o) (ax : pj_axis Q e o) (x : X) :
    sx_quiet Q x x ↔ Origin Q x := by
  have axes := pj_axes g ax
  obtain ⟨sym,_,zero,sh,turn,_⟩ := g
  have s := sx_graph sym zero (sc_live sym sh)
  have m := sc_step sym zero sh (sc_position s turn) axes
  refine ⟨?_,fun z t _ => z t⟩
  intro quiet t hit
  obtain ⟨a,_,d,xa,ea⟩ := turn x
  have br := ev_bridge sym d
  have na : ¬ Origin Q a := fun h => (br.origin xa).mpr h t hit
  have q := (sc_transfer s).mp (sn_move_quiet br xa xa quiet)
  have q' := (ev_axis_quiet axes ((s.origin _).mp zero) ((aligned_change s _ _).mp ea)
    (fun h => na ((s.origin _).mpr h)) a).mp q
  exact (sx_reverse sym zero m ((sc_transfer s).mpr q') na).2 ea

#print axioms ev_axis_quiet
#print axioms ev_axial
#print axioms ev_bridge
#print axioms ev_anisotropy
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
