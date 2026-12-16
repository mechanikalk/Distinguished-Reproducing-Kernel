import ReturnProjectivityFrame
import ReturnProjectivityMirror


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

/-- The ambient incidence and motion tests, with no angular
    recurrence, powers, finite output test or comparison tables. -/
def pj_base (Q : X → X → Prop) (e o : X) :=
  sc_base Q e o ∧ pj_axis Q e o ∧ pj_support Q e

/-- The same projective bound that will give commutativity first
    recovers the transverse line required to form a two-axis chart. -/
theorem pj_plane (base : pj_base Q e o) (bound : pj_bound Q) :
    ∃ i, Spine Q e i o ∧ Anchor Q e := by
  obtain ⟨g,ax,supp⟩ := base
  obtain ⟨f,nf,ef,rest⟩ := pj_transverse g ax supp bound
  have axes := pj_axes g ax
  obtain ⟨sym,thin,zero,sh,turn,test⟩ := g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  have rot := sc_position s turn
  obtain ⟨M,a,m,ao,oe,ae,keep⟩ := sc_step sym zero sh rot axes
  have sl : Slide Q f M := ⟨m,fun {x y} => keep f ef nf x y⟩
  have reach : sx_reach Q e f := fun x => (test x).imp id (rest x)
  exact sc_spine sym zero thin s axes rot sl oe ao ae reach

theorem pj_start : pj_base Q e o ∧ pj_bound Q ↔ ∃ f, Start Q e f o := by
  constructor
  · rintro ⟨base,bound⟩
    obtain ⟨i,p,anc⟩ := pj_plane base bound
    have ab : Abelian Q e i := (pj_bound_iff p).mp bound
    exact ⟨i,start_iff.mpr ((commute_presents p).mpr ⟨anc,(commute_abelian p).mpr ab⟩)⟩
  rintro ⟨_,st⟩
  have p := (sx_table st).spine
  obtain ⟨anc,comm⟩ := (commute_presents p).mp (start_iff.mp st)
  exact ⟨⟨sc_base_of st,pj_axis_of st,pj_mirror p anc⟩,
    (pj_bound_iff p).mpr ((commute_abelian p).mp comm)⟩

theorem pj_cell : pj_base Q e o ∧ pj_bound Q ↔ ∃ K, fj_cell Q e o K :=
  pj_start.trans (dg_start.symm.trans fj_weak.symm)

theorem pj_angle (base : pj_base Q e o) (bound : pj_bound Q) :
    (∀ x, sx_next Q (sx_quiet Q e) x ↔ Aligned Q e x) ∧
    sc_read Q e o (fun M => M) :=
  (dg_start.mpr (pj_start.mp ⟨base,bound⟩)).2

#print axioms pj_base
#print axioms pj_plane
#print axioms pj_start
#print axioms pj_cell
#print axioms pj_angle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
