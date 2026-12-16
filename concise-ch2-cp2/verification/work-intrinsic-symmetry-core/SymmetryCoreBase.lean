import SymmetryCoreChart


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

theorem sc_round (st : Start Q e f o) (rep : sc_repeat Q e o) : rl_round Q e o := by
  obtain ⟨r,s,_⟩ := sx_dual st
  have p := (start_iff.mp st).realizes.spine
  apply (bn_move_round s _ _).mpr
  apply (rl_history r).mpr
  apply (script_sign_history_iff r).mpr
  apply (script_sign_squares_iff r).mpr
  intro x rx
  obtain ⟨a,t⟩ := sc_squares p rep x ((s.radial _ _).mpr rx)
  exact ⟨a,(r.spine.incidence.projective_times r.spine.moves _ _ _).mp
    ((s.times _ _ _ _).mp ((p.incidence.projective_times p.moves _ _ _).mpr t))⟩

def sc_base (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ Origin Q o ∧ sc_shift Q e o ∧
  (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧
  (∀ x, (∃ t, Radial Q e t ∧ Q x t) ∨ sx_quiet Q e x)

theorem sc_base_of (st : Start Q e f o) : sc_base Q e o := by
  obtain ⟨sym,thin,zero,_,turn,test⟩ := sx_env_of st
  have s := sx_graph sym zero (sx_mark (sx_env_of st))
  refine ⟨sym,thin,zero,sc_shift_of st,?_,test⟩
  intro x
  obtain ⟨y,D,d,xy,ey⟩ := turn x
  exact ⟨y,D,sc_turn_of sym s d,xy,ey⟩

theorem sc_build (g : sc_base Q e o) (r : sx_return Q e) (rep : sc_repeat Q e o) :
    ∃ f, Start Q e f o ∧ rl_round Q e o := by
  obtain ⟨sym,thin,zero,sh,turn,test⟩ := g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  have ax := sc_axis sym s zero ne rep
  have rot := sc_position s turn
  have step := sc_step sym zero sh rot ax
  obtain ⟨f,nf,ef⟩ := sx_live ne r
  have reach := sc_reach sym zero ne step r s ax (sc_orient s rot) test nf ef
  obtain ⟨M,a,m,ao,oe,ae,keep⟩ := step
  have sl : Slide Q f M := ⟨m,fun {x y} => keep f ef nf x y⟩
  obtain ⟨i,p,unit⟩ := sc_spine sym zero thin s ax rot sl oe ao ae reach
  have st := start_iff.mpr ((commute_presents p).mpr
    ⟨unit,(commute_abelian p).mpr (sc_abelian p rep)⟩)
  exact ⟨i,st,sc_round st rep⟩

theorem sc_short :
    sc_base Q e o ∧ sx_return Q e ∧ sc_repeat Q e o ↔ ∃ f, Start Q e f o ∧ rl_round Q e o := by
  refine ⟨fun ⟨g,r,p⟩ => sc_build g r p,?_⟩
  rintro ⟨f,st,rep⟩
  exact ⟨sc_base_of st,sx_return_of st,sc_repeat_of st rep⟩

#print axioms sc_round
#print axioms sc_base
#print axioms sc_base_of
#print axioms sc_build
#print axioms sc_short
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
