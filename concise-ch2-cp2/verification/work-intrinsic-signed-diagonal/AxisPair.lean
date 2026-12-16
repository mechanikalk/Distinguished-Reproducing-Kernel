import AxisBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}


theorem transverse_edge (p : Spine Q e f o) (anc : Anchor Q e)
    (gy : Grid Q e f o c y) : Q y f ↔ Plus Q e f e c o := by
  have op := Seed.moves p.incidence p.moves
  have yf := pair_grid p gy (p.incidence.mark p.origin) (adjoint_zero p) (adjoint_unit p)
    (p.times_zero_left (zero_axis p.origin)) (p.unit_right gy.2.1)
    (op.commute p.origin (op.plus_zero gy.2.1 p.origin))
  have h := (pair_hit p yf).trans (anchor_edge p.incidence p.moves anc gy.2.1)
  exact ⟨fun link => by
    obtain ⟨_,ho,add⟩ := h.mp link
    exact p.pin ho ▸ add,fun add => h.mpr ⟨o,p.origin,add⟩⟩

theorem opposite_target (r : ReturnsAt K e f o) :
    ∃ D y, Corresponds D K K ∧ Transport K D ∧ D f y ∧ Links K y f := by
  obtain ⟨p,anc,_⟩ := Release.geometry r
  obtain ⟨c,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin (.inl rfl) (zero_axis p.origin)
  have unit := antipode_unit p neg
  obtain ⟨g,t⟩ := rotation r unit
  obtain ⟨y,fy⟩ := g.1.1 f
  exact ⟨_,y,g,t,fy,(transverse_edge p anc ((rotation_mark p unit).mp fy)).mpr neg⟩

/-- A fresh row in a two-step return to either of two incident
    targets in one orbit forces an incident pair of conjugate labels. -/
theorem two_rows (r : ReturnsAt K e f o) (g : Corresponds D K K)
    (fy : D f y) (edge : Links K y f) (m : Corresponds M K K)
    (t : Transport K M) (fx : M f x) (endpt : M x f ∨ M x y)
    (fresh : ¬ SameRow (Links K) x f) (other : ¬ SameRow (Links K) x y) :
    ∃ i j, Cycle.OrthogonalOutputs K i j := by
  obtain ⟨p,anc,_,_⟩ := Release.geometry r
  have op := Seed.moves p.incidence p.moves
  obtain ⟨c,_,gy⟩ := rotation_image r g fy
  have neg := (transverse_edge p anc gy).mp edge
  obtain ⟨b,hb,sub⟩ := action_factor r (bit:=false) m t
  have gx := (action_mark p hb false).mp (sub _ _ fx)
  have double {w v} (wx : M x w) (gw : Grid (Links K) e f o v w) :
      Times (Links K) e f b b v := by
    obtain ⟨u,d,bu,ub,gd⟩ := acts_product p gx (sub _ _ wx)
    change b=u at bu
    obtain rfl := bu
    obtain rfl := (p.incidence.coords p.moves gw gd (fun _ => Iff.rfl)).2
    exact ub
  rcases endpt with xf|xy
  · have gf := p.incidence.mark p.origin
    have sq := double xf gf
    obtain ⟨v,add⟩ := op.sum_exists p.origin (.inl rfl) hb.radial
    obtain ⟨_,bv⟩ := p.product hb.radial add.1
    have eq := op.single p.origin (p.left_dist add (p.unit_right hb.radial) sq bv) (op.commute p.origin add)
    rw [eq] at bv
    rcases p.split add.1 with z|nz
    · obtain rfl := p.pin z
      obtain rfl := op.cancel p.origin add neg
      exact False.elim (other (p.labels gx gy))
    obtain rfl := p.cancel_right nz bv (p.unit_left add.1)
    exact False.elim (fresh (p.labels gx gf))
  obtain ⟨u,adj,_⟩ := hb
  have hit := (Cycle.edge_square p anc adj (double xy gy)).mpr neg
  exact ⟨_,_,(Cycle.output_iff r).mpr ⟨adj,Cycle.root r adj hit⟩⟩

#print axioms transverse_edge
#print axioms opposite_target
#print axioms two_rows
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReversalAxis
