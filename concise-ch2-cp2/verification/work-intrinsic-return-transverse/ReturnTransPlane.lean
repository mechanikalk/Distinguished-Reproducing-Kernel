import ReturnTransOrigin
import ReturnTransGlobal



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


/-- Here a live radial name only has to be attainable and unique for
    its row. Reading the same target in every frame is not required. -/
def tr_axis (Q : X → X → Prop) (e o : X) :=
  ∀ a, Radial Q e a → a=o ∨
    (∃ D T, sc_pair Q D T ∧ D e a) ∧ ∀ b, SameRow Q a b → b=a

def tr_plane (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ Thin Q ∧ tr_mark Q e o M ∧ tr_step Q e o M ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D x y ∧ Aligned Q e y) ∧
    sx_return Q e ∧ tr_axis Q e o

theorem tr_zero (h : tr_plane Q e o M) : Origin Q o :=
  tr_origin h.1 h.2.2.2.1 h.2.2.1 fun _ r => (h.2.2.2.2.2.2 _ r).imp id And.left

theorem tr_orbit (h : tr_plane Q e o M) : AxisOrbit (sx_edges Q e o) e o := by
  have zero := tr_zero h
  obtain ⟨sym,_,_,step,_,_,axis⟩ := h
  have ne := tr_live sym zero step
  have s := sx_graph sym zero ne
  apply rl_axes_from _ ((s.origin o).mp zero) (fun z => ne ((s.origin e).mpr z))
  intro a ra
  rcases axis a ((s.radial _ _).mpr ra) with eq|⟨⟨_,_,m,ea⟩,pin⟩
  · exact .inl eq
  exact .inr ⟨⟨_,_,sc_link sym s m,ea⟩,fun b row =>
    pin b fun t => (s a t).trans ((row t).trans (s b t).symm)⟩

/-- The projective chart and its calibrated anchor follow before
    testing any order of two paired motions. -/
theorem tr_spine (h : tr_plane Q e o M) : ∃ f, Spine Q e f o ∧ Anchor Q e := by
  have zero := tr_zero h
  have ax := tr_orbit h
  obtain ⟨sym,thin,_,step,turn,r,_⟩ := h
  have ne := tr_live sym zero step
  have s := sx_graph sym zero ne
  have rot := sc_position s turn
  obtain ⟨f,nf,ef⟩ := sx_live ne r
  have reach := sc_reach sym zero ne (tr_previous sym zero step turn ax r)
    r s ax (sc_orient s rot) (tr_resolve sym zero step) nf ef
  obtain ⟨a,ao,ae⟩ := tr_calibrate zero step
  exact sc_spine sym zero thin s ax rot (tr_all sym zero step turn ax r nf ef)
    step.2.1 ao ae reach

theorem tr_slide_all (h : tr_plane Q e o M) (nk : ¬ Origin Q k)
    (ek : sx_quiet Q e k) : Slide Q k M :=
  tr_all h.1 (tr_zero h) h.2.2.2.1 h.2.2.2.2.1 (tr_orbit h) h.2.2.2.2.2.1 nk ek

#print axioms tr_axis
#print axioms tr_plane
#print axioms tr_zero
#print axioms tr_orbit
#print axioms tr_spine
#print axioms tr_slide_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
