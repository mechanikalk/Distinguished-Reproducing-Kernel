import ReturnKeepFree
import ReturnKeepStrong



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


variable {L A B : X → X → X → Prop}


/-- A single diagonal reading in a single reply can replace the
    second incidence comparison. The reading is not prescribed. -/
theorem kp_one_meter : dg_base Q e o ↔
    ∃ L u, FullReply (kp_seed Q e o) L ∧ Equivalent Q (Links L) ∧
      ∀ z, ReadS L o o z ↔ z=u := by
  constructor
  · intro base
    obtain ⟨L,h,_⟩ := kp_meter_iff.mp base
    have w := (kp_every_accepted base h.1).2.1
    obtain ⟨a,f,c,t⟩ := comparison_one.mp w
    exact ⟨L,a,h.1,kp_seen h,(dg_read t).1 o⟩
  rintro ⟨L,u,r,v,m⟩
  obtain ⟨a,b,row,_⟩ := (m u).mpr rfl
  have h := kp_automatic r v row
  obtain ⟨f,g,c,w,ex⟩ := kp_reply (kp_input h).1
  obtain ⟨rfl,rfl⟩ := kp_mark w
  have eq := (m f).mp (kp_meter ex ex.unit)
  exact kp_meter_iff.mpr ⟨_,h,fun z hit => ((m z).mp hit).trans eq.symm⟩

/-- One witness pair supplies the law for every reply and every later
    finite evaluation. The first reply strictly extends the seed. -/
theorem kp_force (r : FullReply (kp_seed Q e o) L) (s : FullReply L A)
    (v : Equivalent Q (Links L)) (w : Equivalent Q (Links A)) :
    dg_base Q e o ∧
    ∀ K, FullReply (kp_seed Q e o) K →
      Subtable (kp_seed Q e o) K ∧ ¬ Subtable K (kp_seed Q e o) ∧
      WholeComparison K ∧ Agree K (Dual Q e true) ∧
      Agree (sh_table K) (Dual Q e false) ∧ (∀ a, dg_uniform K a ↔ a=e) ∧
      ∀ B, dg_run K B → Agree K B ∧ WholeComparison B ∧
        ∃ C, FullReply B C ∧ dg_run K C ∧ Expands B C := by
  have base := kp_repeat.mpr ⟨L,A,r,s,v,w⟩
  obtain ⟨f,st⟩ := dg_start.mp base
  obtain ⟨_,_,_,_,_,no⟩ := kp_proper st
  refine ⟨base,?_⟩
  intro K k
  obtain ⟨h,whole,unit,neg⟩ := kp_every_accepted base k
  obtain ⟨z,cell⟩ := kp_complete (kp_input h).1 e e
  exact ⟨h.2.1,fun sub => no ⟨z,sub _ _ _ cell⟩,whole,kp_every base k,neg,unit,
    fun _ path => dg_progress whole path⟩

/-- The full sentence on separated point names. -/
theorem kp_datum : Thin Q ∧ ir_datum Q ↔
    ∃ e o L A, FullReply (kp_seed Q e o) L ∧ FullReply L A ∧
      Equivalent Q (Links L) ∧ Equivalent Q (Links A) ∧ ptl_cells L := by
  constructor
  · intro g
    obtain ⟨e,o,L,A,h,s,v,cells⟩ := kp_strong.mp g
    exact ⟨e,o,L,A,h.1,s,kp_seen h,v,cells⟩
  rintro ⟨e,o,L,A,r,s,u,v,cells⟩
  exact kp_strong.mpr ⟨e,o,L,A,kp_back r s u,s,v,cells⟩

#print axioms kp_one_meter
#print axioms kp_force
#print axioms kp_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
