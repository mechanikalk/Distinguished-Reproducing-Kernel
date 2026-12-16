import ReturnExposureSeparationQuiet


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

/-- A change invisible to all probes transverse to the axis cannot
    turn a pair of axial points into two distinct directions. -/
theorem ev_axial_closed (g : sc_base Q e o) (ax : pj_axis Q e o)
    (s : ev_step Q x y u) (ex : Aligned Q e x) (ey : Aligned Q e y) :
    Aligned Q e u := by
  obtain ⟨a,b,P,ra,q,p,oa,bu⟩ := ev_residual g ax u
  have zero := g.2.2.1
  have step := sc_step g.1 zero g.2.2.2.1
    (sc_position (sx_graph g.1 zero (sc_live g.1 g.2.2.2.1)) g.2.2.2.2.1) (pj_axes g ax)
  have z : Origin Q b := by
    intro w hit
    have nb : ¬ Origin Q b := fun h => h w hit
    have be := (sx_reverse g.1 zero step q nb).1
    have by' : sx_quiet Q b y :=
      fun t rt h => be _ rt ((ev_axial g ax ey b be t rt).mp h)
    have xe := ev_axial g ax ex b be
    have ae := ev_axial g ax ⟨a,ra,fun _ => Iff.rfl⟩ b be
    have xu := s b by'
    have au : Same Q b a u :=
      fun t rt => (ae t rt).trans ((xe t rt).symm.trans (xu t rt))
    have ob := (p.compare nb oa bu).mpr au
    exact nb ((ev_anisotropy g ax b).mp
      (fun t rt h => zero t ((ob t rt).mpr h)))
  exact ⟨a,ra,dc_parallel_row g.1 p oa bu
    (fun t => ⟨fun h => (zero _ h).elim,fun h => (z _ h).elim⟩)⟩

theorem ev_change (d : Bridge Q Q D) (xa : D x a) (yb : D y b)
    (uc : D u c) (s : ev_step Q x y u) : ev_step Q a b c := by
  intro k q t rt
  obtain ⟨j,jk⟩ := d.right k
  obtain ⟨l,lt,_,rl⟩ := d.flip.ray jk rt
  have eq := s j (sn_move_quiet d.flip jk yb q) l rl
  exact (d.edge xa lt).symm.trans (eq.trans (d.edge uc lt))

/-- Move the fixed point to the reference direction and then use
    axial closure. This proof does not use a chart or a dimension bound. -/
theorem ev_alignment (g : sc_base Q e o) (ax : pj_axis Q e o) (s : ev_step Q x y u)
    (a : Aligned Q x y) : Aligned Q u y := by
  obtain ⟨b,D,m,yb,eb⟩ := g.2.2.2.2.1 y
  have d := ev_bridge g.1 m
  obtain ⟨l,xl⟩ := d.left x
  obtain ⟨c,uc⟩ := d.left u
  have h := sx_graph g.1 g.2.2.1 (sc_live g.1 g.2.2.2.1)
  rcases (pj_axes g ax).1 b ((aligned_change h e b).mp eb) with bo|⟨M,N,p,mb⟩
  · have by' : Origin Q b := bo.symm ▸ g.2.2.1
    exact ⟨_,zero_axis ((d.origin yb).mpr by'),fun _ => Iff.rfl⟩
  have bl := four_aligned d yb xl (total_aligned_flip a)
  have el := (aligned_change h _ _).mpr (total_on_axis p mb ((aligned_change h _ _).mp bl))
  have ec := ev_axial_closed g ax (ev_change d xl yb uc s) el eb
  have bc := (aligned_change h _ _).mpr
    ((p.1.2.2 mb c).mp ((aligned_change h _ _).mp (total_aligned_flip ec)))
  exact four_aligned d.flip uc yb bc

#print axioms ev_axial_closed
#print axioms ev_change
#print axioms ev_alignment
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
