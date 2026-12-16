import ReturnExposureSigned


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

/-- Read every comparison with the same reference pair. Each
    reading uses one dilation on both reference positions. -/
def rf_gauge (Q : X → X → Prop) (e b : X) :=
  (∀ z, Radial Q e z → ev_link Q e b z b → z=e) ∧
  ∀ x y, ∃ D u v, Dilation Q D ∧ D e u ∧ D b v ∧ ev_link Q x y u v

def rf_law (Q : X → X → Prop) (e o : X) :=
  sc_base Q e o ∧ pj_axis Q e o ∧ ∃ b, rf_gauge Q e b

theorem rf_silent (g : sc_base Q e o) (ax : pj_axis Q e o) (gauge : rf_gauge Q e b)
    (qx : sx_quiet Q e x) (qy : sx_quiet Q e y) : Aligned Q x y := by
  obtain ⟨_,u,_,d,de,_,link⟩ := gauge.2 x y
  refine ev_reverse link _ (ev_quiet_test g ax) ?_ qx qy
  intro qu _
  have zero := g.2.2.1
  have rot := sc_position (sx_graph g.1 zero (sc_live g.1 g.2.2.2.1)) g.2.2.2.2.1
  have step := sc_step g.1 zero g.2.2.2.1 rot (pj_axes g ax)
  have z : Origin Q u := fun k hit =>
    (sx_reverse g.1 zero step qu (fun no => no k hit)).2 ⟨u,d.ray de,fun _ => Iff.rfl⟩
  exact total_aligned_flip ⟨_,zero_axis z,fun _ => Iff.rfl⟩

theorem rf_input (g : sc_base Q e o) (ax : pj_axis Q e o) (gauge : rf_gauge Q e b) :
    ev_input Q e o := by
  have pin : ev_unit Q e := ⟨b,gauge.1⟩
  obtain ⟨_,off⟩ := ev_outside g ax pin
  obtain ⟨f,nf,ef⟩ := ev_off g ax off
  have reach : sx_reach Q e f := fun x =>
    (g.2.2.2.2.2 x).imp id (fun q => rf_silent g ax gauge ef q)
  have s := sx_graph g.1 g.2.2.1 (sc_live g.1 g.2.2.2.1)
  have rot := sc_position s g.2.2.2.2.1
  have axes := pj_axes g ax
  obtain ⟨M,a,m,ao,oe,ae,keep⟩ := sc_step g.1 g.2.2.1 g.2.2.2.1 rot axes
  have sl : Slide Q f M := ⟨m,fun {x y} => keep f ef nf x y⟩
  obtain ⟨_,p,_⟩ := sc_spine g.1 g.2.2.1 g.2.1 s axes rot sl oe ao ae reach
  exact ⟨g,ax,ev_cover_of p,pin⟩

theorem rf_shared (h : ev_input Q e o) (gauge : rf_gauge Q e b) : ev_shared Q := by
  obtain ⟨_,st⟩ := ev_forward h
  have p := st.1.spine
  have ab : Abelian Q e _ := ev_commute p h.2.2.2
  intro M m
  obtain ⟨_,_,v,_⟩ := ev_uniform p ab m
  obtain ⟨x,mx⟩ := m.1 e
  obtain ⟨y,my⟩ := m.1 b
  obtain ⟨D,u,t,d,de,db,s⟩ := gauge.2 x y
  exact (ev_both_iff p ab m v).mpr
    (ev_sample p ab gauge.1 m v ⟨x,y,D,u,t,mx,my,d,de,db,s⟩)

theorem rf_forward (h : rf_law Q e o) : ev_input Q e o ∧ ev_shared Q := by
  obtain ⟨g,ax,_,gauge⟩ := h
  have input := rf_input g ax gauge
  exact ⟨input,rf_shared input gauge⟩

#print axioms rf_gauge
#print axioms rf_law
#print axioms rf_silent
#print axioms rf_input
#print axioms rf_shared
#print axioms rf_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
