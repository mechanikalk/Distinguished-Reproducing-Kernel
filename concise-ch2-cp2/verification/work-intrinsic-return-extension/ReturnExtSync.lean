import ReturnExtPresent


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

variable {U V : X → X → Prop}
variable {S : X → Prop} {W : (X → X → Prop) → X → X → Prop}

/-- One run advances the quiet directions and only the common
    motion. The two meeting legs do not advance with the run. -/
def ex_sync (Q : X → X → Prop) (e o : X) :=
  ∃ S W, sc_run Q e S W ∧ S e ∧ (∀ x, S x → Aligned Q e x) ∧ ex_readout Q e o W

theorem ex_replace (sym : ∀ x y, Q x y → Q y x) (init : sc_read Q e o (fun M => M))
    (h : ex_whole Q (fun D => ∃ C, sc_pair Q C C ∧ D = Chain C C)) :
    ex_readout Q e o (fun C => Chain C C) := by
  intro a ra
  rcases init a ra with eq|⟨M,N,m,all⟩
  · exact .inl eq
  obtain ⟨U,V,_,g,⟨C,c,rfl⟩,path,_⟩ := h M N m
  have full := ex_chain sym g (sc_join c c)
  refine .inr ⟨U,V,C,g,c,?_⟩
  intro A B p y
  refine (all A B p y).trans ?_
  constructor
  · rintro ⟨x,w,ex,xw,row⟩
    obtain ⟨z,b,xz,bz,bw⟩ := path _ _ xw
    exact ⟨x,z,b,w,ex,xz,bz,bw,row⟩
  rintro ⟨x,z,b,w,ex,xz,bz,bw,row⟩
  obtain ⟨v,xv⟩ := m.1.1 x
  obtain ⟨t,u,xt,ut,uv⟩ := path _ _ xv
  have vw := sc_row full (x:=x) (y:=v) (z:=w)
    ⟨u,⟨t,xt,ut⟩,uv⟩ ⟨b,⟨z,xz,bz⟩,bw⟩
  exact ⟨x,v,ex,xv,fun k => (vw k).trans (row k)⟩

theorem ex_replay (g : ir_base Q e o) (c : sc_cycle Q e o) :
    ex_readout Q e o (fun C => Chain C C) := by
  obtain ⟨_,_,_,_,_,_,d,_,_,_,st,rep⟩ := ir_solve g c
  obtain ⟨S,W,run,_,_,read⟩ := c
  exact ex_replace g.1 (sc_single run read) (ex_lift_whole d.flip (ex_frame st rep))

theorem ex_sync_iff (g : ir_base Q e o) : ex_sync Q e o ↔ sc_cycle Q e o := by
  constructor
  · rintro ⟨_,_,run,atE,ret,h⟩
    exact ex_recover g run atE ret h
  intro c
  exact ⟨_,_,sc_twice Q e,(ir_angular g c e).mpr ⟨e,.inl rfl,fun _ => Iff.rfl⟩,
    fun x => (ir_angular g c x).mp,ex_replay g c⟩

theorem ex_input : ir_datum Q ↔ ∃ e o, ir_base Q e o ∧ ex_sync Q e o := by
  constructor
  · rintro ⟨e,o,g,c⟩
    exact ⟨e,o,g,(ex_sync_iff g).mpr c⟩
  rintro ⟨e,o,g,h⟩
  exact ⟨e,o,g,(ex_sync_iff g).mp h⟩

#print axioms ex_sync
#print axioms ex_replace
#print axioms ex_replay
#print axioms ex_sync_iff
#print axioms ex_input
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
