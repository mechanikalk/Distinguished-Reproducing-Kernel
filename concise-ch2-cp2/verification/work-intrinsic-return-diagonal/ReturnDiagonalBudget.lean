import ReturnDiagonalCheck
import ReturnDiagonalScale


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

/-- One represented bound for all mutual column readings.
    This is an inverse problem distinct from preserving a unit. -/
def dg_budget (K : X → X → X → Prop) (e : X) :=
  ∃ b y, Projective.pairing (Links K) e y y b ∧ dg_checked K e b

/-- The matching requirement with an arbitrary bound forces square roots
    even when the input and witness have unrelated diagonal status. -/
theorem dg_force (r : ReturnsAt K e f o) (test : dg_budget K e) : cl_full K := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨b,y,pair,h⟩ := test
  have sb := diagonal_square p anc pair
  obtain ⟨m,i,neg,ii⟩ := dg_pole r h
  obtain ⟨fm,mm⟩ := antipode_data p neg
  apply dg_scale r sb neg ii
  intro x d k z fx xd bb dd large
  have mul := p.incidence.projective_times p.moves
  have cm : Cube (Links K) e m m :=
    ⟨e,(mul _ _ _).mpr mm,(mul _ _ _).mpr (p.unit_left fm.1)⟩
  obtain ⟨_,sq,cu⟩ := xd
  have xx := (mul _ _ _).mp sq
  have cx := (mul _ _ _).mp cu
  have fd := (fx.product p fx xx xx).product p fx cx (ab cx)
  rcases dg_alternative r sb h fd (pp_emit r fx.1 ⟨_,sq,cu⟩) with root|db
  · exact .inl root
  obtain ⟨u,xm⟩ := p.product fx.1 fm.1
  obtain ⟨n,dm⟩ := p.product fd.1 fm.1
  have dn := p.left_dist neg (p.unit_right fd.1) dm (p.times_zero_right fd.1)
  have fn := fd.product p fm dm (ab dm)
  have un := Range.cube_pair p ab (show Cube (Links K) e x d from ⟨_,sq,cu⟩) cm xm dm
  rcases dg_alternative r sb h fn (pp_emit r (product_axis xm) un) with ⟨v,vv⟩|nb
  · exact .inr ⟨n,v,dn,vv⟩
  exact (large (dg_bound p ab bb dd dn db nb)).elim

/-- In the converse direction all the witnesses can achieve zero surplus. -/
theorem dg_zero (r : ReturnsAt K e f o) (full : cl_full K) : dg_checked K e o := by
  obtain ⟨p,anc,_⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  intro x d xe ex
  obtain ⟨a,s,t,ae,ea,ss⟩ := pp_root r (cl_history r full) xe
  obtain ⟨u,st,de⟩ := pp_square r ae ea ss
  have ts := Cycle.flip r ea ae
  have fd := Cycle.flip r xe ex
  obtain ⟨k,dd⟩ := p.product fd.1 fd.1
  have norm := line_pair p fd.1 fd dd
  exact ⟨a,e,s,t,u,d,k,k,k,ae,ea,st,de,line_pair p ts.1 ts ss,norm,norm,
    (p.incidence.projective_plus p.moves _ _ _).mpr (op.plus_zero norm.1 p.origin),
    (norm_test p anc _ _).mpr (norm_refl p norm.1)⟩

/-- On an evaluated table the stronger cell test is exactly bounded
    reverse comparison. The bound can then be taken to be zero. -/
theorem dg_budget_iff (r : ReturnsAt K e f o) :
    (dg_budget K e ↔ ptl_cells K) ∧ (dg_budget K e ↔ dg_checked K e o) := by
  have cell := (cl_iff r).trans ((pp_iff r).symm.trans (ptl_cell_iff r).symm)
  have back : dg_checked K e o → dg_budget K e :=
    fun t => ⟨o,o,origin_pair r.spine o,t⟩
  exact ⟨⟨fun t => cell.mp (dg_force r t),fun t => back (dg_zero r (cell.mpr t))⟩,
    ⟨fun t => dg_zero r (dg_force r t),back⟩⟩

#print axioms dg_budget
#print axioms dg_force
#print axioms dg_zero
#print axioms dg_budget_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
