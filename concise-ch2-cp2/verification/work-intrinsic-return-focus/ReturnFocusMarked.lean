import ReturnFocusGeometry
import ReturnFocusHeat
import ReturnFocusMap
import ReturnFocusLock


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

/-- Existence of local witnesses indexed by points. The input
    contains neither iteration over predicates nor universal
    quantification over motions. -/
def fc_input (Q : X → X → Prop) (e o : X) :=
  fc_local Q e o ∧ fc_targets Q e o ∧ fc_loop Q

theorem fc_marked : fc_input Q e o ↔ ir_base Q e o ∧ sc_cycle Q e o := by
  refine ⟨?_,fun ⟨g,c⟩ => ⟨fc_local_of g c,fc_targets_of g c,fc_loop_of g c⟩⟩
  rintro ⟨h,targets,loop⟩
  have sym := fc_sym h
  obtain ⟨zero,ne,loc,step,turn,resolve⟩ := fc_prepare h
  obtain ⟨Y,R,G,E,F,O,d,sep,pin,de,dz,p,anc⟩ := rs_plane sym zero ne step turn resolve loc
  have axes := rs_orbit_map d de dz sep loc
  have rot := fc_rotations (ir_push_sym d sym) (ir_orientation d sym de turn)
  have pairs := fc_targets_map d de dz pin sep targets
  have edge := fc_loop_map d loop
  obtain ⟨i,phase⟩ := fc_loop_phase p anc edge
  have ab : Abelian R E F := by
    intro a b c m
    exact fc_abelian p (fc_polar p anc pairs) phase
      (fun x y => fc_commute p anc axes sep rot pairs x y) m
  have st : Start R E F O := start_iff.mpr ((commute_presents p).mpr
    ⟨anc,(commute_abelian p).mpr ab⟩)
  exact ir_iff.mpr ⟨pin,Y,R,G,E,F,O,d,sep,de,dz,st,fc_round st pairs edge⟩

theorem fc_residual : fc_input Q e o ↔ rs_input Q e o :=
  fc_marked.trans rs_marked.symm

theorem fc_binary :
    (∃ e o, fc_input Q e o) ↔ ∃ e, Equivalent Q (Links (dc_rebuild Q e)) ∧ ir_table (dc_rebuild Q e) := by
  refine Iff.trans (b := ir_datum Q) ?_ dc_binary
  exact exists_congr fun _ => exists_congr fun _ => fc_marked

theorem fc_chart (r : ReturnsAt K e f o) :
    fc_input (Links K) e o ↔ fc_targets (Links K) e o ∧ fc_loop (Links K) :=
  fc_residual.trans (rs_contact.trans ((ct_balance r).trans
    (and_congr (fc_heat r).symm (fc_loop_iff r).symm)))

#print axioms fc_input
#print axioms fc_marked
#print axioms fc_residual
#print axioms fc_binary
#print axioms fc_chart
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
