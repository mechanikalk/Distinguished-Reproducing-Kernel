import StateTurn
import StateExchangeEntry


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

/-- The very first set of copies contains a row distinguished
    by one old incidence. In a returned frame use (1,1) for the
    copy and (-1,1) for the distinguishing point. -/
theorem st_witness (r : ReturnsAt K e f o) :
    ∃ v x, SameProbes (Links K) e e v e ∧ Links K e x ∧ ¬ Links K v x := by
  obtain ⟨p,anc,_,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨d,neg⟩ := op.solve p.origin re (zero_axis p.origin)
  have rd := (antipode_data p neg).1.1
  have ed := (anchor_edge p.incidence p.moves anc rd).mpr ⟨o,p.origin,neg⟩
  obtain ⟨v,gv⟩ := p.incidence.make p.moves re re
  obtain ⟨x,gx⟩ := p.incidence.make p.moves rd re
  have xe := pair_grid p gx (p.row_zero re) (adjoint_unit p) (adjoint_zero p)
    (p.unit_right rd) (p.times_zero_right re) (op.plus_zero rd p.origin)
  have xv := pair_grid p gx gv (adjoint_unit p) (adjoint_unit p)
    (p.unit_right rd) (p.unit_right re) (op.commute p.origin neg)
  have eq := (probe_equal p (p.unit_pair rd) xe).mpr rfl
  have miss := (probe_equal p xv (p.unit_pair (zero_axis p.origin))).mpr rfl
  exact ⟨v,x,st_line p gv,links_swap ((pr_edge eq).mp (links_swap ed)),
    fun h => p.origin e ((pr_edge miss).mp (links_swap h))⟩

/-- The first condition does not prescribe a marked frame. The new
    row and the observation distinguishing it from the old one supply
    both nontriviality and contact. -/
def st_input (K : X → X → X → Prop) :=
  ∃ e f o v x, OrbitEquation K e f o ∧ pp_axis K e o ∧ lg_near K e ∧
    SameProbes (Links K) e e v e ∧ Links K e x ∧ ¬ Links K v x ∧ st_test K e v

/-- The old frame can require renormalizing its second mark. -/
theorem st_return (g : OrbitEquation K e f o) (ax : pp_axis K e o) (near : lg_near K e)
    (ex : Links K e x) (vx : ¬ Links K v x) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o :=
  se_return g ax near ⟨e,v,fun eq => vx (eq ▸ ex)⟩ ex

theorem st_exact : st_input K ↔ cl_datum K := by
  constructor
  · rintro ⟨e,f,o,v,x,g,ax,near,sv,ex,vx,test⟩
    obtain ⟨_,_,r⟩ := st_return g ax near ex vx
    exact st_local.mpr ⟨datum_full r.datum,e,v,r.active,sv,fun row => vx ((row x).mpr ex),test⟩
  intro d
  obtain ⟨e,f,o,r⟩ := comparison_one.mp d.1
  obtain ⟨v,x,sv,ex,vx⟩ := st_witness r
  exact ⟨e,f,o,v,x,r.2,pp_axis_of r,fun a _ => r.rawOrient a,sv,ex,vx,
    (st_test_iff r r.active sv (fun row => vx ((row x).mpr ex))).mpr (cl_exact.mp d).2⟩

/-- Neither distinct names nor any form of axis exchange is required
    separately when the repeat law and one change of incidence are used. -/
theorem st_lean : st_input K ↔
    ∃ e f o x y, OrbitEquation K e f o ∧ lg_repeat K e o ∧ lg_near K e ∧
      Links K e x ∧ ¬ Links K e y := by
  refine st_exact.trans ?_
  constructor
  · intro d
    obtain ⟨e,i,o,h⟩ := cl_unmarked.mp d
    obtain ⟨⟨f,g⟩,rep,near,_,x,ex⟩ := se_repeat.mpr ⟨i,h⟩
    exact ⟨e,f,o,x,o,g,rep,near,ex,fun eo => (pp_exact.mp h).1.spine.origin e (links_swap eo)⟩
  rintro ⟨e,f,o,x,y,g,rep,near,ex,ey⟩
  exact se_datum.mpr ⟨⟨x,y,fun eq => ey (eq ▸ ex)⟩,e,o,⟨f,g⟩,rep,near,x,ex⟩

#print axioms st_witness
#print axioms st_input
#print axioms st_return
#print axioms st_exact
#print axioms st_lean
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
