import IntrinsicRowsRepeat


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

theorem ir_angular (g : ir_base Q e o) (c : sc_cycle Q e o) (x : X) :
    sx_next Q (sx_quiet Q e) x ↔ Aligned Q e x := by
  obtain ⟨r,rep⟩ := ir_shorten g c
  have pin : DistinctAxis Q e := ir_distinct g rep
  obtain ⟨sym,zero,sh,turn,_⟩ := g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  have ax := sc_axis sym s zero ne rep
  have step := sc_step sym zero sh (sc_position s turn) ax
  constructor
  · rintro ⟨f,nf,ef,fx⟩
    exact sx_shorten sym zero ne step r nf ef fx
  rintro ⟨w,rw,row⟩
  have rx : Radial Q e x := (pin rw (fun t => (row t).symm)).symm ▸ rw
  obtain ⟨f,nf,ef⟩ := sx_live ne r
  obtain ⟨M,_,m,_,oe,_,keep⟩ := step
  have sl : Slide Q f M := ⟨m,fun {u v} => keep f ef nf u v⟩
  refine ⟨f,nf,ef,?_⟩
  intro t rt xt
  have quiet := sx_other ((s.origin o).mp zero) ax (bn_move_slide s sl) oe
    (x:=t) ⟨t,(s.radial f _).mp rt,fun _ => Iff.rfl⟩
  exact zero _ ((s o x).mpr ((quiet x ((s.radial _ _).mp rx)).mpr ((s t x).mp (sym _ _ xt))))

theorem ir_cycle_map (d : Bridge Q R G) (de : G e E) (do' : G o O) (s : DistinctAxis R E)
    (g : ir_base Q e o) (c : sc_cycle Q e o) : sc_cycle R E O := by
  have rep := (ir_shorten g c).2
  have two (A : Y) : sx_next R (sx_quiet R E) A ↔ Aligned R E A := by
    obtain ⟨x,dx⟩ := d.right A
    exact (ir_next_iff d de dx).symm.trans ((ir_angular g c x).trans (ir_aligned d de dx))
  exact ⟨_,_,sc_twice R E,(two _).mpr ⟨_,.inl rfl,fun _ => Iff.rfl⟩,
    fun _ => (two _).mp,sc_square (ir_repeat (ir_distinct g rep) s d de do' rep)⟩

theorem ir_descend (d : Bridge Q R G) (de : G e E) (do' : G o O)
    (sep : ∀ x y, SameRow R x y → x=y) (g : ir_base Q e o) (c : sc_cycle Q e o) :
    sc_base R E O ∧ sc_cycle R E O :=
  ⟨ir_relax.mpr ⟨fun h bad => bad (sep _ _ h),ir_base_map d de do' g⟩,
    ir_cycle_map d de do' (fun _ h => sep _ _ h) g c⟩

#print axioms ir_angular
#print axioms ir_cycle_map
#print axioms ir_descend
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
