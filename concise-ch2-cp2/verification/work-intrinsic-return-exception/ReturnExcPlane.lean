import ReturnExcIsolation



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


/-- A separate test for the projective plane. Its return occurs at
    the reference alone and it requests no walk reaching other targets. -/
def ex_plane (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ tr_step Q e o M ∧ ct_axis Q e o ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y)

theorem ex_plane_zero (g : ex_plane Q e o M) : Origin Q o := by
  obtain ⟨sym,_,step,loc,rot⟩ := g
  apply ex_origin sym (ex_shift_of step) loc.1 (fun _ r => ct_partner loc r)
  intro x
  obtain ⟨y,D,d,xy,a⟩ := rot x
  exact ⟨y,D,⟨d.1,d.2.1,rb_turn_edge sym d⟩,xy,a⟩

theorem ex_plane_spine (g : ex_plane Q e o M) : ∃ f, Spine Q e f o ∧ Anchor Q e := by
  have zero := ex_plane_zero g
  obtain ⟨sym,thin,step,loc,turn⟩ := g
  have ne := tr_live sym zero step
  have s := sx_graph sym zero ne
  have ax : AxisOrbit (sx_edges Q e o) e o := by
    apply rl_axes_from _ ((s.origin o).mp zero) (fun z => ne ((s.origin e).mpr z))
    intro a ra
    rcases loc.2 a ((s.radial _ _).mpr ra) with eq|⟨⟨_,_,m,ea⟩,pin⟩
    · exact .inl eq
    exact .inr ⟨⟨_,_,sc_link sym s m,ea⟩,fun b row =>
      pin b fun t => (s a t).trans ((row t).trans (s b t).symm)⟩
  have rot := sc_position s turn
  obtain ⟨f,nf,ef⟩ := sx_live ne loc.1
  have reach := sc_reach sym zero ne (tr_previous sym zero step turn ax loc.1)
    loc.1 s ax (sc_orient s rot) (tr_resolve sym zero step) nf ef
  obtain ⟨a,ao,ae⟩ := tr_calibrate zero step
  exact sc_spine sym zero thin s ax rot (tr_all sym zero step turn ax loc.1 nf ef)
    step.2.1 ao ae reach

theorem ex_plane_iff : ex_plane Q e o M ↔ tr_plane Q e o M := by
  constructor
  · intro g
    have z := ex_plane_zero g
    obtain ⟨_,p,a⟩ := ex_plane_spine g
    obtain ⟨s,t,m,loc,u⟩ := g
    exact ⟨s,t,⟨zero_axis z,Polar.clean p a e,tr_calibrate z m⟩,m,u,loc⟩
  rintro ⟨s,t,_,m,u,loc⟩
  exact ⟨s,t,m,loc,u⟩

theorem ex_order : tr_chart Q e o M ↔
    ex_plane Q e o M ∧ ∀ D T, sc_pair Q D T → ge_cross Q e D T :=
  tr_order_iff.trans (and_congr ex_plane_iff.symm Iff.rfl)

/-- This identifies all full replies without requiring the stronger
    simultaneous walks or the original three calibration clauses. -/
theorem ex_select (g : ex_plane Q e o M)
    (cross : ∀ D T, sc_pair Q D T → ge_cross Q e D T) :
    (∃ K, FullReply (kp_seed Q e o) K) ∧
    ∀ K, FullReply (kp_seed Q e o) K → WholeComparison K ∧
      Agree K (Dual Q e true) ∧ Agree (sh_table K) (Dual Q e false) ∧
      (∀ a, dg_uniform K a ↔ a=e) :=
  tr_selection (ex_plane_iff.mp g) cross

#print axioms ex_plane
#print axioms ex_plane_zero
#print axioms ex_plane_spine
#print axioms ex_plane_iff
#print axioms ex_order
#print axioms ex_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
