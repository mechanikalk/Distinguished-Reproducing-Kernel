import ReturnDiagonalRun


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

variable {P : X → X → Prop} {L : X → X → X → Prop}

/-- The same unit controls the two signed measurements and all recovered
    operations, in every reachable state. -/
theorem dg_every (r : ReturnsAt K e f o) (path : dg_run K L) :
    Agree K L ∧ CoherentMove Eq (Links K) (Links L) e e K L ∧
    ∃ B, FullReply L B ∧ dg_run K B ∧ Expands L B := by
  obtain ⟨eq,w,next⟩ := dg_progress (datum_full r.datum) path
  obtain ⟨u,v,z,s⟩ := comparison_one.mp w
  have same := datum_functional s.datum o z e u ((eq o z e).mp (r.1.1 z)) (positive_column s o)
  subst u
  have h : RealizesTable (Links K) e f o K := ⟨r.datum,r.expand.edges⟩
  have k : RealizesTable (Links L) e v z L := ⟨s.datum,s.expand.edges⟩
  refine ⟨eq,(coherent_iff h k).mpr ⟨⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩⟩,?_⟩,next⟩
  rintro x y t _ _ _ rfl rfl rfl
  exact eq x y t

/-- Compare any two evaluations directly, through any chosen incidence
    correspondence. The labels may move even though the unit must match. -/
theorem dg_compare (r : ReturnsAt K e f o) (s : ReturnsAt L a b c)
    (g : Bridge (Links K) (Links L) D) (dx : D x u) (dy : D y v) (edge : Links K x y) :
    (Corresponds D K L ↔ D e a) ∧
    (Corresponds D K L ↔ ∃ z w, ReadS K x x z ∧ ReadS L u u w ∧ D z w) ∧
    (Corresponds D K L ↔ ∃ z w, ReadQ K x y z ∧ ReadQ L u v w ∧ D z w) ∧
    (Corresponds D K L ↔ CoherentMove D (Links K) (Links L) e a K L) := by
  have h : RealizesTable (Links K) e f o K := ⟨r.datum,r.expand.edges⟩
  have k : RealizesTable (Links L) a b c L := ⟨s.datum,s.expand.edges⟩
  have full : Corresponds D K L ↔ D e a :=
    ⟨fun d => ((state_iff h k).mp d).2,fun t => carry_full h k g t⟩
  obtain ⟨p,anc,ab,j⟩ := geometry r
  obtain ⟨p',anc',ab',j'⟩ := geometry s
  obtain ⟨q,t⟩ := read_both p anc ab true j
  obtain ⟨q',t'⟩ := read_both p' anc' ab' true j'
  refine ⟨full,full.trans ((dg_one_spread p anc p' anc' D x u).symm.trans ?_),
    full.trans ((dg_one_quadrance p anc p' anc' g dx dy edge).symm.trans ?_),(coherent_iff h k).symm⟩
  · exact exists_congr fun z => exists_congr fun w =>
      and_congr (t x x z).symm (and_congr (t' u u w).symm Iff.rfl)
  exact exists_congr fun z => exists_congr fun w =>
    and_congr (q x y z).symm (and_congr (q' u v w).symm Iff.rfl)

#print axioms dg_every
#print axioms dg_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
