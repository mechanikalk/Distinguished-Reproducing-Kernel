import ModMeasure
import ModCellReturn
import ModComplete

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open PencilMoves (product_axis zero_axis)
open Concise.FieldModel.PhaseGrowth (SymmetricReturn)
open Probes (Entries)
variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {B : X → X → X} {e f o x y z a b c d r s t u v m w k i j : X}

theorem from_full (law : ReturnsAt K e f o) (full : Basis.Full (Links K) e f i) :
    FixedRoots (Links K) e f ∧ ∃ j, Cycle.OrthogonalOutputs K i j := by
  have h := (Flow.ready_iff.mp (Basis.full_iff.mp full)).1
  exact ⟨complete_roots law full,(Cycle.phase_iff law).mpr
    (same_origin_support h law.spine.sweep law.spine.origin).2.2.1⟩

/-- The two table tests are recovered simultaneously, with no field
    and no extra square-root or orientation hypothesis. -/
theorem recovery (B : X → X → X) (p : Common.DatumTest (Entries B) e f o) :
    SymmetricReturn B ∧ ∃ x y, B x y ≠ B y x := by
  have law := ((Common.criterion _).mp p).1
  obtain ⟨_,full⟩ := Common.full p
  obtain ⟨roots,_,test⟩ := from_full law full
  exact ⟨(symmetric_iff B law).mpr roots,distinct_cells law test⟩

theorem original (B : X → X → X) (closed : Flow.ClosedTable (Entries B))
    (whole : WholeComparison (Entries B)) :
    SymmetricReturn B ∧ ∃ x y, B x y ≠ B y x := by
  obtain ⟨_,_,_,p⟩ := (Common.original _).mpr ⟨closed,whole⟩
  exact recovery B p

/-- Either measurement graph reads back exactly the same requirements. -/
theorem readback (law : ReturnsAt (Entries B) e f o) (measure : OrbitMeasure (Entries B) L) :
    (SymmetricReturn B ∧ ∃ x y, B x y ≠ B y x) ↔
      RatioFrames L ∧
        ∀ n, DrawNorm L n ↔ ∃ b, DrawReal L b ∧ DrawRead L DrawMultiply b b n := by
  constructor
  · rintro ⟨h,asym⟩
    have roots := (symmetric_iff B law).mp h
    obtain ⟨_,_,test⟩ := normalize B law roots asym
    exact ⟨⟨_,_,orientations law test measure⟩,(measured_roots law measure).mp roots⟩
  rintro ⟨⟨u,_,_,all,_⟩,squares⟩
  have graph := (orbit_measure_at law.datum).mp measure
  have d := links_tests law.datum
  have eq := table_phase_image d.1.geometry (sight_row_graph d graph) u
  obtain ⟨_,test⟩ := (Cycle.phase_iff law).mpr (eq.mp ((all u).mpr (.inl rfl)))
  exact ⟨(symmetric_iff _ law).mpr ((measured_roots law measure).mpr squares),
    distinct_cells law test⟩

/-- One opposite pair works on every graph. All scalar operations and
    square witnesses here are drawings in the recovered geometry. -/
theorem selection (K : X → X → X → Prop) (closed : Flow.ClosedTable K) (whole : WholeComparison K) :
    ∃ e f o i j, ReturnsAt K e f o ∧ FixedRoots (Links K) e f ∧
      Cycle.OrthogonalOutputs K i j ∧ i≠j ∧
      (∃ D, CentralMotion K D ∧ SquaresTo K D (HalfTurn (Links K)) ∧ D e i) ∧
      ∀ L, OrbitMeasure K L → RatioArithmetic L ∧ Agree (Reconstruction L) K ∧
        (∀ x, TablePhase L x ↔ x=i ∨ x=j) ∧ DrawFormulas L i ∧ DrawFormulas L j ∧
        ∀ n, DrawNorm L n ↔ ∃ b, DrawReal L b ∧ DrawRead L DrawMultiply b b n := by
  obtain ⟨e,f,o,p⟩ := (Common.original _).mpr ⟨closed,whole⟩
  have law := ((Common.criterion _).mp p).1
  obtain ⟨i,full⟩ := Common.full p
  obtain ⟨roots,j,test⟩ := from_full law full
  refine ⟨e,f,o,i,j,law,roots,test,(Cycle.orientations law test).1,
    (Cycle.central law).mp ⟨j,test⟩,?_⟩
  intro L measure
  obtain ⟨ar,eq,_⟩ := whole.ratios.2 L (whole.positive_graph.mpr measure)
  obtain ⟨_,all,first,second⟩ := orientations law test measure
  exact ⟨ar,eq,all,first,second,(measured_roots law measure).mp roots⟩

#print axioms from_full
#print axioms recovery
#print axioms original
#print axioms readback
#print axioms selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RootCell
