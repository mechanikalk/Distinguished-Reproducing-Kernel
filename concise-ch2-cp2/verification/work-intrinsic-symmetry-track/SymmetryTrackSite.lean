import SymmetryTrackFill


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

/-- A single reference point, with the silent point marked for
    the displacement. There is no transverse mark. -/
def sx_site (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧ sx_step Q e o ∧
  (∀ x, ∃ y D, ProbeSymmetry Q D ∧ D x y ∧ Aligned Q e y) ∧ sx_free Q e ∧ sx_fill Q e o

theorem sx_site_of (st : Start Q e f o) : sx_site Q e o := by
  obtain ⟨sym,thin,z,_⟩ := sn_start st
  exact ⟨sym,thin,z,sx_step_of st,sn_align st,sx_free_of (start_iff.mp st).realizes.spine,
    sx_fill_of st⟩

theorem sx_incidence (h : sx_site Q e o) : Equivalent Q (Links (sx_edges Q e o)) := by
  obtain ⟨sym,_,z,⟨_,a,_,_,_,ae,_⟩,_⟩ := h
  exact sx_graph sym z (fun n => n a (sym _ _ ae))

theorem sx_once (h : sx_site Q e o) (rep : rl_round Q e o) : rl_once Q e o := by
  have s := sx_incidence h
  exact (bn_move_once s e o).mpr (br_once ((bn_move_round s e o).mp rep))

theorem sx_find (h : sx_site Q e o) (one : rl_once Q e o) :
    ∃ f, ¬ Origin Q f ∧ sx_quiet Q e f := by
  let A := sx_edges Q e o
  have s := sx_incidence h
  obtain ⟨sym,_,zero,⟨M,a,m,_,oe,ae,_⟩,turn,⟨D,x,y,d,ee,xy,sep⟩,_⟩ := h
  have ne : ¬ Origin Q e := fun no => no a (sym _ _ ae)
  have rot : Orient A e := by
    intro v
    obtain ⟨w,T,t,vw,aw⟩ := sx_position s turn v
    exact ⟨w,⟨T,sx_keep s t,vw⟩,aw⟩
  have free : sx_free (Links A) e := ⟨D,x,y,bn_move_symmetry s d,ee,xy,
    fun k => sep (fun z => (s _ _).trans ((k z).trans (s _ _).symm))⟩
  obtain ⟨f,nf,miss⟩ := sx_hidden ((s.origin _).mp zero)
    (fun z => ne ((s.origin e).mpr z)) (sx_axis s zero ne one) rot
    (parallel_under s m) oe free
  exact ⟨f,fun z => nf ((s.origin _).mp z),fun t rt hit =>
    miss t ((s.radial _ _).mp rt) ((s _ _).mp hit)⟩

theorem sx_complete (h : sx_site Q e o) (one : rl_once Q e o)
    (nf : ¬ Origin Q f) (quiet : sx_quiet Q e f) : sx_base Q e f o := by
  obtain ⟨sym,thin,zero,⟨M,a,m,ao,oe,ae,keep⟩,turn,_,fill⟩ := h
  have sl : Slide Q f M := ⟨m,fun {x y} => keep f quiet nf x y⟩
  exact sx_reduce sym thin zero ⟨M,a,sl,ao,oe,ae⟩ turn (sx_pencil fill quiet nf zero) one

theorem sx_plain : sx_site Q e o ∧ rl_once Q e o ↔ ∃ i, Start Q e i o := by
  constructor
  · rintro ⟨h,one⟩
    obtain ⟨f,nf,hf⟩ := sx_find h one
    obtain ⟨i,st,_⟩ := sx_start (sx_complete h one nf hf) one
    exact ⟨i,st⟩
  rintro ⟨i,st⟩
  exact ⟨sx_site_of st,(sx_of_start st).2⟩

#print axioms sx_site
#print axioms sx_site_of
#print axioms sx_incidence
#print axioms sx_once
#print axioms sx_find
#print axioms sx_complete
#print axioms sx_plain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
