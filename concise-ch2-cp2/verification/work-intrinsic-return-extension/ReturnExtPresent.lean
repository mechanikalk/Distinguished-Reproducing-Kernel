import ReturnExtLift
import ReturnExtExtract
import ReturnExtNames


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

theorem ex_equiv (s : Equivalent Q D) : Bridge Q D Eq := by
  refine ⟨fun x => ⟨x,rfl⟩,fun y => ⟨y,rfl⟩,?_⟩
  rintro x y _ _ rfl rfl
  exact s x y

/-- On a chart the existence of one meeting for each motion,
    with the starting point allowed to vary, is already exact. -/
theorem ex_chart (st : Start Q e f o) :
    ex_sample Q (fun D => ∃ C, sc_pair Q C C ∧ D = Chain C C) ↔ rl_round Q e o := by
  obtain ⟨r,s,_⟩ := sx_dual st
  have b := ex_equiv s
  refine Iff.trans ?_ ((bn_move_round s e o).trans (rl_history r)).symm
  refine Iff.trans ?_ ((ro_iff r).trans (cl_iff r))
  constructor
  · intro h
    exact (ex_all r).mpr ((ex_global_two r).mp (ex_lift_sample b h))
  intro h
  exact ex_lift_sample b.flip ((ex_global_two r).mpr ((ex_all r).mp h))

theorem ex_frame (st : Start Q e f o) (rep : rl_round Q e o) :
    ex_whole Q (fun D => ∃ C, sc_pair Q C C ∧ D = Chain C C) := by
  obtain ⟨r,s,_⟩ := sx_dual st
  have b := ex_equiv s
  exact ex_lift_whole b.flip ((ex_global_two r).mp (ex_lift_sample b ((ex_chart st).mpr rep)))

/-- Construct separated names from the first reading, transfer
    only the sample, and recover the old return on those names. -/
theorem ex_recover (g : ir_base Q e o) (run : sc_run Q e S W)
    (atE : S e) (ret : ∀ x, S x → Aligned Q e x) (h : ex_readout Q e o W) :
    sc_cycle Q e o := by
  have ret' : sx_return Q e := ⟨S,sc_layer run,atE,ret⟩
  obtain ⟨Y,R,G,E,F,O,d,sep,pin,de,do',st⟩ :=
    ex_names g ret' (ex_initial g.1 run h)
  have sample := ex_lift_sample d (ex_force g run atE ret h)
  exact (ir_iff.mpr ⟨pin,Y,R,G,E,F,O,d,sep,de,do',st,(ex_chart st).mp sample⟩).2

#print axioms ex_equiv
#print axioms ex_chart
#print axioms ex_frame
#print axioms ex_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
