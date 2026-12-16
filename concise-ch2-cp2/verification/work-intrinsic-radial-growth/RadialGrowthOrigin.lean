import RadialGrowthContact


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

theorem rg_constant (h : ir_table K) (zero : Origin (Links K) x) :
    ∃ a, ConstantRow K x a := by
  obtain ⟨_,_,_,L,G,E,F,O,_,_,_,d,_,_,k,_,_,r,_⟩ := rg_view h
  obtain ⟨u,dx⟩ := d.left x
  have eq := r.spine.pin ((d.origin dx).mp zero)
  subst u
  obtain ⟨a,da⟩ := d.right E
  refine ⟨a,?_⟩
  intro y
  obtain ⟨_,dy⟩ := d.left y
  exact (k dx dy da).mpr (r.1.1 _)

theorem rg_zero (h : ir_table K) (ho : Origin (Links K) o)
    (xx : K x x a) (xo : K x o a) : Origin (Links K) x := by
  obtain ⟨_,_,_,L,G,E,F,O,_,_,_,d,_,_,k,_,_,r,_⟩ := rg_view h
  obtain ⟨u,dx⟩ := d.left x
  obtain ⟨v,do'⟩ := d.left o
  obtain ⟨w,da⟩ := d.left a
  have eq := r.spine.pin ((d.origin do').mp ho)
  subst v
  have re := (geometry r).2.2.2
  have col := (re u O E).mpr (compact_at_origin r.spine u).2
  have we := datum_functional r.datum _ _ _ _ ((k dx do' da).mp xo) col
  exact (d.origin dx).mpr ((ball_compact_unit r ((k dx dx da).mp xx)).mp we)

/-- An output-preserving map into a fixed state must preserve isolation
    when its image includes the isolated point. -/
theorem rg_send_zero {Y : Type} {L : Y → Y → Y → Prop} (h : ir_table K) (l : ir_table L)
    (i : Y → X) (keep : ∀ u v w, L u v w → K (i u) (i v) (i w))
    {p : Y} (zero : Origin (Links K) (i p)) {u : Y} (z : Origin (Links L) u) :
    Origin (Links K) (i u) := by
  obtain ⟨a,row⟩ := rg_constant l z
  exact rg_zero h zero (keep _ _ _ (row u)) (keep _ _ _ (row p))

theorem rg_send_edge {Y : Type} {L : Y → Y → Y → Prop} (h : ir_table K)
    (i : Y → X) (keep : ∀ u v w, L u v w → K (i u) (i v) (i w))
    {p : Y} (zero : Origin (Links K) (i p)) {u v : Y} (edge : Links L u v) :
    Links K (i u) (i v) := by
  have via {u v : Y} (a : KernelEdges L u v) : KernelEdges K (i u) (i v) := by
    obtain ⟨z,w,k,c⟩ := a
    obtain ⟨b,row⟩ := rg_constant h (rg_zero h zero (keep _ _ _ (c z)) (keep _ _ _ (c p)))
    exact ⟨_,b,keep _ _ _ k,row⟩
  exact edge.imp via via

#print axioms rg_constant
#print axioms rg_zero
#print axioms rg_send_zero
#print axioms rg_send_edge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
