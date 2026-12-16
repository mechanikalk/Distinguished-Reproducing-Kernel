import BinaryReturnMoveScan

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

theorem bn_move_along (s : Equivalent Q R) (m : AlongPencil Q k M) :
    AlongPencil R k M :=
  ⟨⟨m.total,fun nk h u v => (s.same _ _ _).mp
    (m.keep (fun h => nk ((s.origin _).mp h)) ((s.same _ _ _).mpr h) u v)⟩,
   fun t => (s.same _ _ _).mp (m.stays t)⟩

theorem bn_move_column (s : Equivalent Q R) (h : PencilColumn Q o x y u) :
    PencilColumn R o x y u := by
  obtain ⟨w,p,k,M,live,m,ox,wu⟩ := h
  refine ⟨w,?_,k,M,fun r => live ((s.origin _).mpr r),bn_move_along s m,ox,wu⟩
  rcases p with eq|⟨N,n,oo,yw⟩
  · exact .inl eq
  exact .inr ⟨N,parallel_under s n,oo,yw⟩

theorem bn_move_path (s : Equivalent Q R) (h : PencilPath Q o x y u v) :
    PencilPath R o x y u v := by
  intro S stable
  exact h S ⟨fun a b c col => stable.1 a b c (bn_move_column s col),
    fun a b c col => stable.2.1 a b c (bn_move_column s col),stable.2.2⟩

theorem bn_move_grid (s : Equivalent Q R) (h : Grid Q e f a b z) :
    Grid R e f a b z := by
  obtain ⟨ra,rb,az,d,w,⟨ed,fd⟩,dw,bw,zw⟩ := h
  exact ⟨(s.radial _ _).mp ra,(s.radial _ _).mp rb,(s.same _ _ _).mp az,
    d,w,⟨(s.same _ _ _).mp ed,(s.same _ _ _).mp fd⟩,(s.radial _ _).mp dw,
    (s.same _ _ _).mp bw,(s.same _ _ _).mp zw⟩

theorem bn_move_panel (s : Equivalent Q R) (h : PencilPanel Q e f o a b c d) :
    PencilPanel R e f o a b c d := by
  obtain ⟨x,y,u,v,g₁,g₂,g₃,g₄,path⟩ := h
  exact ⟨x,y,u,v,bn_move_grid s g₁,bn_move_grid s g₂,bn_move_grid s g₃,
    bn_move_grid s g₄,bn_move_path s path⟩

theorem bn_move_track (s : Equivalent Q R) (p : PencilTrack Q e f o b h z t) :
    PencilTrack R e f o b h z t :=
  fun P start step => p P start
    (fun x y u v run a d => step x y u v run (bn_move_panel s a) (bn_move_panel s d))

/-- Replacing incidence by a pointwise equivalent graph leaves
    every output at its original label, including all failed reads. -/
theorem bn_move_table (s : Equivalent Q R) (e f o : X) :
    Agree (br_table Q e f o) (br_table R e f o) := by
  intro x y z
  refine and_congr (bn_move_axis s e x) (and_congr (bn_move_axis s e y) ?_)
  exact exists_congr fun h => exists_congr fun t => exists_congr fun b =>
    and_congr (bn_move_entry s e f o e e h) (and_congr (bn_move_stop s e f o t)
      (and_congr (bn_move_entry s e f o x y b)
        ⟨bn_move_track s,bn_move_track s.reverse⟩))

#print axioms bn_move_along
#print axioms bn_move_column
#print axioms bn_move_path
#print axioms bn_move_grid
#print axioms bn_move_panel
#print axioms bn_move_track
#print axioms bn_move_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

